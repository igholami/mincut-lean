import Mathlib
import ExactMinCut.Graph.PathExtrema

/-!
# King's reduction: the Borůvka tree of a tree preserves path minima

Paper reference: §4 ("minima on their tree paths can be found in linear time … [DRT1992,
BuchsbaumEtAl2008]"). This is the first half of the standard linear-time offline tree-path
extremum route (King 1997, "A simpler minimum spanning tree verification algorithm"): Borůvka's
algorithm run on the tree `T` itself produces a *full branching* tree `B` whose leaves are the
vertices of `T` and whose path extrema between leaves equal those of `T`. The second half
(Komlós's comparison scheme on `B`) is in `LinPM/Komlos.lean`.

**Conventions** (those of `Graph/PathExtrema.lean` and `PathMinLift.lean`; maximum spanning tree
setting, so the queries are path **minima**): `T : RootedTree V`, the tree edges are the non-root
vertices `g` (standing for `g — parent g`), with weights `W g` in a linear order `β`. `OnPath u v g`
(`¬(Anc u g ↔ Anc v g)`) is membership of `g` in `T.pathEdges u v` (`onPath_iff_mem`).

**The Borůvka hierarchy** (`Hier`). Phase-`i` component labels `lab i : V → ℕ` (`lab 0` injective:
singletons), and the edge `sel i x` chosen by the phase-`i` component of `x`: a maximum-weight edge
crossing that component (`sel_max`), crossing it whenever some edge does (`sel_cross`). Phase `i+1`
components are the classes joined by edges internal at phase `i` or chosen at phase `i` (`step`).
The Borůvka tree `B` has one node `(i, lab i x)` per phase and component, parent
`(i + 1, lab (i + 1) x)`, and the edge above `(i, lab i x)` has weight `W (sel i x)`. So the
`B`-path between leaves `u ≠ v` consists of the nodes `(j, lab j u)`, `(j, lab j v)` for `j`
below the merge phase `L` (the least `L` with `lab L u = lab L v`).

**Results.**
* Path combinatorics: `onPath_trans` (`pathEdges` is a symmetric difference), `path_sub_of_joined`
  and `joined_of_path` (in a tree, `u, v` are joined by an edge set iff it contains their path),
  `exists_cross` (a path between a vertex in a set and one outside crosses the set),
  **`two_cross`** (a path between two vertices outside a set that crosses it at one edge crosses it
  at a second edge).
* `Hier.conv`: components are convex (all path edges of two vertices of a component are internal);
  `Hier.mono`: components only merge.
* **`Hier.king`** (King's theorem, threshold form): for injective weights, some edge of the
  `T`-path of `u, v` has weight `≤ t` iff some edge of the `B`-path does:
  `(∃ g, OnPath u v g ∧ W g ≤ t) ↔ ∃ j < L, W (sel j u) ≤ t ∨ W (sel j v) ≤ t`.
  With `t` the query weight this is exactly the `F`-light test (`PathMin.pmAll_lightFor`) on `B`.
* **`Hier.king_min`**: the path minima are equal (as attained values).
* **Full branching**: `Hier.two_children` (while there are two components, every component is
  merged with another one), `Hier.two_mul_ncomp_le` (the number of components at least halves),
  `Hier.ncomp_mul_pow_le` (`ncomp i · 2^i ≤ n` until one component is left), `Hier.ncomp_le_one`
  (after `2^i > n` phases a single component), and `Hier.sum_ncomp_le` (the tree `B` has at most
  `2n` nodes). All leaves of `B` are at the same depth by construction (every leaf has exactly one
  ancestor per phase).
-/

namespace ExactMinCut.Model.Programs.LinPM

open ExactMinCut.Graph Finset

noncomputable section

variable {V : Type*} (T : RootedTree V)

/-! ### Paths and crossings in a rooted tree -/

/-- `g` lies on the path of `u` and `v` (as the tree edge `g — parent g`). -/
def OnPath (u v g : V) : Prop := ¬(T.Anc u g ↔ T.Anc v g)

/-- The edges joining `x` and its ancestor-chain: tree edges below `a` above `x`. -/
def Vt (x a g : V) : Prop := T.Anc x g ∧ ¬T.Anc a g

/-- Joined by tree edges in `K`. -/
def JoinedBy (K : V → Prop) : V → V → Prop :=
  Relation.EqvGen fun a b => K a ∧ a ≠ T.root ∧ b = T.parent a

variable {T}

lemma onPath_ne_root {u v g : V} (h : OnPath T u v g) : g ≠ T.root := by
  rintro rfl
  exact h ⟨fun _ => T.anc_root v, fun _ => T.anc_root u⟩

lemma onPath_symm {u v g : V} : OnPath T u v g ↔ OnPath T v u g := by
  unfold OnPath; constructor <;> intro h h' <;> exact h h'.symm

lemma onPath_self {u g : V} : ¬OnPath T u u g := fun h => h Iff.rfl

/-- `pathEdges` is a symmetric difference: an edge on the path of `u, w` is on the path of
`u, v` or of `v, w`. -/
lemma onPath_trans {u v w g : V} (h : OnPath T u w g) : OnPath T u v g ∨ OnPath T v w g := by
  unfold OnPath at *
  by_cases h1 : T.Anc u g <;> by_cases h2 : T.Anc v g <;> by_cases h3 : T.Anc w g <;> simp_all

lemma ne_parent_of_ne_root {g : V} (hg : g ≠ T.root) : T.parent g ≠ g := by
  intro h
  exact hg (T.eq_root_of_iterate (k := 1) one_pos h)

/-- The path of a vertex and its parent is the single edge `g`. -/
lemma onPath_parent {g h : V} (hg : g ≠ T.root) : OnPath T g (T.parent g) h ↔ h = g := by
  unfold OnPath
  rw [T.anc_iff_of_ne_root (x := g) h]
  constructor
  · intro H
    by_contra hne
    exact H ⟨fun h1 => h1.resolve_left hne, fun h1 => Or.inr h1⟩
  · rintro rfl H
    exact T.not_anc_parent_self hg (H.1 (Or.inl rfl))

lemma onPath_iff_vt [Fintype V] [DecidableEq V] {u v g : V} :
    OnPath T u v g ↔ Vt T u (T.lca u v) g ∨ Vt T v (T.lca u v) g := by
  unfold OnPath Vt
  rw [T.lca_anc_iff]
  by_cases h1 : T.Anc u g <;> by_cases h2 : T.Anc v g <;> simp_all

lemma onPath_iff_mem [Fintype V] [DecidableEq V] {u v : V} {g : T.TEdge} :
    OnPath T u v g ↔ g ∈ T.pathEdges u v := by
  rw [T.mem_pathEdges]; rfl

/-- Joined by `K` implies the path lies in `K`. -/
theorem path_sub_of_joined {K : V → Prop} {x y : V} (h : JoinedBy T K x y) :
    ∀ g, OnPath T x y g → K g := by
  induction h with
  | rel a b hab =>
    obtain ⟨hK, ha, rfl⟩ := hab
    intro g hg
    rw [onPath_parent ha] at hg
    exact hg ▸ hK
  | refl a => intro g hg; exact absurd hg onPath_self
  | symm a b _ ih => intro g hg; exact ih g (onPath_symm.1 hg)
  | trans a b c _ _ ih1 ih2 =>
    intro g hg
    rcases onPath_trans (v := b) hg with h | h
    · exact ih1 g h
    · exact ih2 g h

/-- Climbing: a vertical segment inside `K` joins its ends. -/
theorem joined_of_vt {K : V → Prop} {x a : V} (hxa : T.Anc x a) (hK : ∀ g, Vt T x a g → K g) :
    JoinedBy T K x a := by
  obtain ⟨k, rfl⟩ := hxa
  induction k generalizing x with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    by_cases hxe : x = T.parent^[k + 1] x
    · rw [← hxe]; exact Relation.EqvGen.refl _
    · have hx : x ≠ T.root := by
        rintro rfl; exact hxe (T.iterate_root _).symm
      have hKx : K x := hK x ⟨T.anc_refl x, fun h => hxe (T.anc_antisymm ⟨k + 1, rfl⟩ h)⟩
      have h1 : JoinedBy T K x (T.parent x) := Relation.EqvGen.rel _ _ ⟨hKx, hx, rfl⟩
      have h2 : JoinedBy T K (T.parent x) (T.parent^[k] (T.parent x)) := by
        apply ih
        rintro g ⟨hg1, hg2⟩
        refine hK g ⟨T.anc_trans (T.anc_parent x) hg1, ?_⟩
        rwa [Function.iterate_succ_apply]
      rw [Function.iterate_succ_apply]
      exact Relation.EqvGen.trans _ _ _ h1 h2

/-- A path inside `K` joins its ends. -/
theorem joined_of_path [Fintype V] [DecidableEq V] {K : V → Prop} {x y : V}
    (hK : ∀ g, OnPath T x y g → K g) : JoinedBy T K x y := by
  obtain ⟨hx, hy, -⟩ := T.lca_spec x y
  have h1 := joined_of_vt (K := K) hx fun g hg => hK g (onPath_iff_vt.2 (Or.inl hg))
  have h2 := joined_of_vt (K := K) hy fun g hg => hK g (onPath_iff_vt.2 (Or.inr hg))
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)

variable (T) in
/-- `g` crosses the vertex set `P`. -/
def Crs (P : V → Prop) (g : V) : Prop := ¬(P g ↔ P (T.parent g))

lemma crs_ne_root {P : V → Prop} {g : V} (h : Crs T P g) : g ≠ T.root := by
  rintro rfl; exact h (by rw [T.parent_root])

lemma iff_of_joined {P : V → Prop} {x y : V} (h : JoinedBy T (fun g => ¬Crs T P g) x y) :
    (P x ↔ P y) := by
  induction h with
  | rel a b hab =>
    obtain ⟨hK, -, rfl⟩ := hab
    unfold Crs at hK; push Not at hK; tauto
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- **A path from inside to outside crosses.** -/
theorem exists_cross [Fintype V] [DecidableEq V] {P : V → Prop} {x y : V} (h : ¬(P x ↔ P y)) :
    ∃ g, OnPath T x y g ∧ Crs T P g := by
  by_contra hne
  push Not at hne
  exact h (iff_of_joined (joined_of_path fun g hg => hne g hg))

/-- **A vertical segment from inside to outside crosses.** -/
theorem exists_cross_vt {P : V → Prop} {x a : V} (hxa : T.Anc x a) (h : ¬(P x ↔ P a)) :
    ∃ g, Vt T x a g ∧ Crs T P g := by
  by_contra hne
  push Not at hne
  exact h (iff_of_joined (joined_of_vt hxa fun g hg => hne g hg))

/-- One orientation of `two_cross`. -/
theorem two_cross_aux [Fintype V] [DecidableEq V] {P : V → Prop} {u v e : V} (hu : ¬P u)
    (hv : ¬P v) (heu : T.Anc u e) (hev : ¬T.Anc v e) (hc : Crs T P e) :
    ∃ f, OnPath T u v f ∧ f ≠ e ∧ Crs T P f := by
  obtain ⟨hul, hvl, -⟩ := T.lca_spec u v
  set l := T.lca u v
  have hle : ¬T.Anc l e := fun h => hev (T.anc_trans hvl h)
  have hel : T.Anc e l := (T.anc_chain heu hul).resolve_right hle
  have hne : e ≠ l := fun h => hle (h ▸ T.anc_refl e)
  have heroot : e ≠ T.root := crs_ne_root hc
  have hpel : T.Anc (T.parent e) l := ((T.anc_iff_of_ne_root (x := e) l).1 hel).resolve_left
    (Ne.symm hne)
  by_cases hPe : P e
  · obtain ⟨f, ⟨hf1, hf2⟩, hf3⟩ := exists_cross_vt (P := P) heu (by tauto)
    refine ⟨f, fun H => ?_, fun h => hf2 (h ▸ T.anc_refl e), hf3⟩
    have hvf : T.Anc v f := H.1 hf1
    have : T.Anc l f := (T.lca_anc_iff u v f).2 ⟨hf1, hvf⟩
    exact hf2 (T.anc_trans hel this)
  · have hPp : P (T.parent e) := by unfold Crs at hc; tauto
    by_cases hPl : P l
    · obtain ⟨f, ⟨hf1, hf2⟩, hf3⟩ := exists_cross_vt (P := P) hvl (by tauto)
      refine ⟨f, fun H => ?_, fun h => hev (h ▸ hf1), hf3⟩
      have huf : T.Anc u f := H.2 hf1
      exact hf2 ((T.lca_anc_iff u v f).2 ⟨huf, hf1⟩)
    · obtain ⟨f, ⟨hf1, hf2⟩, hf3⟩ := exists_cross_vt (P := P) hpel (by tauto)
      have huf : T.Anc u f := T.anc_trans heu (T.anc_trans (T.anc_parent e) hf1)
      refine ⟨f, fun H => ?_, fun h => T.not_anc_parent_self heroot (h ▸ hf1), hf3⟩
      exact hf2 ((T.lca_anc_iff u v f).2 ⟨huf, H.1 huf⟩)

/-- **Second crossing.** A path between two vertices outside `P` which crosses `P` at `e` crosses
it at a second edge `f ≠ e`. -/
theorem two_cross [Fintype V] [DecidableEq V] {P : V → Prop} {u v e : V} (hu : ¬P u) (hv : ¬P v)
    (he : OnPath T u v e) (hc : Crs T P e) : ∃ f, OnPath T u v f ∧ f ≠ e ∧ Crs T P f := by
  by_cases heu : T.Anc u e
  · exact two_cross_aux hu hv heu (fun h => he ⟨fun _ => h, fun _ => heu⟩) hc
  · have hev : T.Anc v e := by by_contra h; exact he ⟨fun h' => absurd h' heu, fun h' => absurd h' h⟩
    obtain ⟨f, hf1, hf2, hf3⟩ := two_cross_aux hv hu hev heu hc
    exact ⟨f, onPath_symm.1 hf1, hf2, hf3⟩

/-! ### The Borůvka hierarchy -/

variable (T)

/-- The phase-`i` component of `x` is crossed by `g`. -/
def Cross (ℓ : V → ℕ) (x g : V) : Prop := Crs T (fun z => ℓ z = ℓ x) g

/-- **The Borůvka hierarchy of a tree.** -/
structure Hier {β : Type*} [LinearOrder β] (W : V → β) where
  /-- component labels at phase `i` -/
  lab : ℕ → V → ℕ
  /-- the edge chosen by the phase-`i` component of `x` -/
  sel : ℕ → V → V
  lab_zero : ∀ x y, lab 0 x = lab 0 y → x = y
  sel_congr : ∀ i x y, lab i x = lab i y → sel i x = sel i y
  sel_cross : ∀ i x, (∃ g, Cross T (lab i) x g) → Cross T (lab i) x (sel i x)
  sel_max : ∀ i x g, Cross T (lab i) x g → W g ≤ W (sel i x)
  step : ∀ i x y, lab (i + 1) x = lab (i + 1) y ↔
    JoinedBy T (fun g => lab i g = lab i (T.parent g) ∨
      ∃ z, (∃ h, Cross T (lab i) z h) ∧ sel i z = g) x y

namespace Hier

variable {T} {β : Type*} [LinearOrder β] {W : V → β} (H : Hier T W)

/-- The edges joining phase-`i + 1` components. -/
def K (i : ℕ) (g : V) : Prop :=
  H.lab i g = H.lab i (T.parent g) ∨ ∃ z, (∃ h, Cross T (H.lab i) z h) ∧ H.sel i z = g

lemma step' (i : ℕ) (x y : V) : H.lab (i + 1) x = H.lab (i + 1) y ↔ JoinedBy T (H.K i) x y :=
  H.step i x y

/-- An edge of `K i` is internal at phase `i + 1`. -/
lemma internal_of_K {i : ℕ} {g : V} (hg : g ≠ T.root) (h : H.K i g) :
    H.lab (i + 1) g = H.lab (i + 1) (T.parent g) :=
  (H.step' i _ _).2 (Relation.EqvGen.rel _ _ ⟨h, hg, rfl⟩)

/-- **Components are convex.** -/
theorem conv (i : ℕ) {x y : V} (h : H.lab i x = H.lab i y) :
    ∀ g, OnPath T x y g → H.lab i g = H.lab i (T.parent g) := by
  cases i with
  | zero =>
    intro g hg
    exact absurd (H.lab_zero _ _ h ▸ hg) onPath_self
  | succ i =>
    intro g hg
    exact H.internal_of_K (onPath_ne_root hg)
      (path_sub_of_joined ((H.step' i x y).1 h) g hg)

/-- Labels are determined by internal paths. -/
lemma lab_eq_of_path [Fintype V] [DecidableEq V] (i : ℕ) {x y : V}
    (h : ∀ g, OnPath T x y g → H.lab i g = H.lab i (T.parent g)) : H.lab i x = H.lab i y := by
  by_contra hne
  obtain ⟨g, hg, hc⟩ := exists_cross (T := T) (P := fun z => H.lab i z = H.lab i x) (x := x)
    (y := y) (by simp only [true_iff]; exact Ne.symm hne)
  exact hc (by simp only [h g hg])

/-- **Components only merge.** -/
theorem mono [Fintype V] [DecidableEq V] {i : ℕ} {x y : V} (h : H.lab i x = H.lab i y) :
    H.lab (i + 1) x = H.lab (i + 1) y :=
  (H.step' i x y).2 (joined_of_path fun g hg => Or.inl (H.conv i h g hg))

theorem mono_le [Fintype V] [DecidableEq V] {i j : ℕ} (hij : i ≤ j) {x y : V}
    (h : H.lab i x = H.lab i y) : H.lab j x = H.lab j y := by
  induction hij with
  | refl => exact h
  | step _ ih => exact H.mono ih

lemma cross_congr {i : ℕ} {x y g : V} (h : H.lab i x = H.lab i y) :
    Cross T (H.lab i) x g ↔ Cross T (H.lab i) y g := by
  unfold Cross Crs; rw [h]

/-- **King's theorem** (threshold form). For weights injective on the tree edges, some edge of the
`T`-path of `u, v` has weight `≤ t` iff some edge of the `B`-path does; the `B`-path consists of
the edges above `(j, lab j u)` and `(j, lab j v)` for `j` below the merge phase `L`. -/
theorem king [Fintype V] [DecidableEq V]
    (hinj : ∀ g h, g ≠ T.root → h ≠ T.root → W g = W h → g = h)
    {u v : V} {L : ℕ} (hL : H.lab L u = H.lab L v) (hmin : ∀ j < L, H.lab j u ≠ H.lab j v)
    (t : β) :
    (∃ g, OnPath T u v g ∧ W g ≤ t) ↔ ∃ j < L, W (H.sel j u) ≤ t ∨ W (H.sel j v) ≤ t := by
  constructor
  · rintro ⟨g0, hg0, hg0t⟩
    -- the minimum edge `e` of the path
    classical
    obtain ⟨e, he, hemin⟩ := (univ.filter fun g => OnPath T u v g).exists_min_image W
      ⟨g0, by simp [hg0]⟩
    simp only [mem_filter, mem_univ, true_and] at he hemin
    have het : W e ≤ t := (hemin g0 hg0).trans hg0t
    have heroot := onPath_ne_root he
    -- the phase at which `e` becomes internal
    have hex : ∃ k, H.lab k e = H.lab k (T.parent e) := ⟨L, H.conv L hL e he⟩
    have hk0 : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0] at this
      exact ne_parent_of_ne_root heroot (H.lab_zero _ _ this).symm
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hcross : H.lab i e ≠ H.lab i (T.parent e) := Nat.find_min hex (by omega)
    have hint : H.lab (i + 1) e = H.lab (i + 1) (T.parent e) := by
      have := Nat.find_spec hex; rwa [hi] at this
    have hKe : H.K i e := path_sub_of_joined ((H.step' i _ _).1 hint) e
      ((onPath_parent heroot).2 rfl)
    obtain ⟨z, hz, hze⟩ := hKe.resolve_left hcross
    have hzc : Cross T (H.lab i) z e := hze ▸ H.sel_cross i z hz
    have hiL : i < L := by
      by_contra hle
      push Not at hle
      exact hcross (H.conv i (H.mono_le hle hL) e he)
    by_cases hzu : H.lab i u = H.lab i z
    · exact ⟨i, hiL, Or.inl (by rw [H.sel_congr i u z hzu, hze]; exact het)⟩
    by_cases hzv : H.lab i v = H.lab i z
    · exact ⟨i, hiL, Or.inr (by rw [H.sel_congr i v z hzv, hze]; exact het)⟩
    exfalso
    obtain ⟨f, hf, hfe, hfc⟩ := two_cross (P := fun y => H.lab i y = H.lab i z) hzu hzv he hzc
    have h1 : W f ≤ W e := hze ▸ H.sel_max i z f hfc
    have h2 : W e ≤ W f := hemin f hf
    exact hfe (hinj f e (onPath_ne_root hf) heroot (le_antisymm h1 h2))
  · rintro ⟨j, hj, hjt | hjt⟩
    · obtain ⟨g, hg, hgc⟩ := exists_cross (P := fun z => H.lab j z = H.lab j u) (x := u) (y := v)
        (by simp only [true_iff]; exact Ne.symm (hmin j hj))
      exact ⟨g, hg, (H.sel_max j u g hgc).trans hjt⟩
    · obtain ⟨g, hg, hgc⟩ := exists_cross (P := fun z => H.lab j z = H.lab j v) (x := v) (y := u)
        (by simp only [true_iff]; exact hmin j hj)
      exact ⟨g, onPath_symm.1 hg, (H.sel_max j v g hgc).trans hjt⟩

/-- **Path minima are equal.** For `u ≠ v` (so `0 < L`), the minimum weight on the `T`-path equals
the minimum weight on the `B`-path: every value on either side is bounded below by a value
attained on the other side. -/
theorem king_min [Fintype V] [DecidableEq V]
    (hinj : ∀ g h, g ≠ T.root → h ≠ T.root → W g = W h → g = h)
    {u v : V} {L : ℕ} (hL : H.lab L u = H.lab L v) (hmin : ∀ j < L, H.lab j u ≠ H.lab j v) :
    (∀ g, OnPath T u v g → ∃ j < L, W (H.sel j u) ≤ W g ∨ W (H.sel j v) ≤ W g) ∧
      (∀ j < L, ∃ g, OnPath T u v g ∧ W g ≤ W (H.sel j u)) ∧
      (∀ j < L, ∃ g, OnPath T u v g ∧ W g ≤ W (H.sel j v)) := by
  refine ⟨fun g hg => (H.king hinj hL hmin (W g)).1 ⟨g, hg, le_rfl⟩, fun j hj => ?_, fun j hj => ?_⟩
  · exact (H.king hinj hL hmin _).2 ⟨j, hj, Or.inl le_rfl⟩
  · exact (H.king hinj hL hmin _).2 ⟨j, hj, Or.inr le_rfl⟩

/-! ### Full branching and the size of `B` -/

/-- **Every component has a sibling.** While two components remain, every phase-`i` component is
merged at phase `i + 1` with a different phase-`i` component. -/
theorem two_children [Fintype V] [DecidableEq V] {i : ℕ} {x : V}
    (h : ∃ y, H.lab i y ≠ H.lab i x) :
    ∃ y, H.lab i y ≠ H.lab i x ∧ H.lab (i + 1) y = H.lab (i + 1) x := by
  obtain ⟨y0, hy0⟩ := h
  obtain ⟨g, -, hg⟩ := exists_cross (P := fun z => H.lab i z = H.lab i x) (x := x) (y := y0)
    (by simp only [true_iff]; exact hy0)
  have hs := H.sel_cross i x ⟨g, hg⟩
  set s := H.sel i x
  have hsr : s ≠ T.root := crs_ne_root hs
  have hint := H.internal_of_K hsr (Or.inr ⟨x, ⟨g, hg⟩, rfl⟩)
  unfold Cross Crs at hs
  by_cases hsx : H.lab i s = H.lab i x
  · have hp : H.lab i (T.parent s) ≠ H.lab i x := fun h => hs ⟨fun _ => h, fun _ => hsx⟩
    exact ⟨T.parent s, hp, by rw [← hint]; exact H.mono hsx⟩
  · have hp : H.lab i (T.parent s) = H.lab i x := by tauto
    exact ⟨s, hsx, by rw [hint]; exact H.mono hp⟩

/-- The number of phase-`i` components. -/
def ncomp [Fintype V] (i : ℕ) : ℕ := (univ.image (H.lab i)).card

/-- **Halving.** While two components remain, the number of components at least halves. -/
theorem two_mul_ncomp_le [Fintype V] [DecidableEq V] {i : ℕ} (h2 : 2 ≤ H.ncomp i) :
    2 * H.ncomp (i + 1) ≤ H.ncomp i := by
  classical
  have htwo : ∀ x, ∃ y, H.lab i y ≠ H.lab i x := by
    intro x
    by_contra hall
    push Not at hall
    have : univ.image (H.lab i) ⊆ {H.lab i x} := by
      intro c hc
      obtain ⟨y, -, rfl⟩ := mem_image.1 hc
      exact mem_singleton.2 (hall y)
    have := card_le_card this
    unfold ncomp at h2
    rw [card_singleton] at this
    omega
  -- fibre of a phase-`i+1` label: the phase-`i` labels below it
  let S : ℕ → Finset ℕ := fun d => (univ.filter fun x => H.lab (i + 1) x = d).image (H.lab i)
  have hdisj : (univ.image (H.lab (i + 1)) : Set ℕ).PairwiseDisjoint S := by
    intro d _ d' _ hdd'
    rw [Function.onFun, disjoint_left]
    intro c hc hc'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    obtain ⟨x', hx', hxx'⟩ := mem_image.1 hc'
    simp only [mem_filter, mem_univ, true_and] at hx hx'
    exact hdd' (hx ▸ hx' ▸ H.mono hxx'.symm)
  have hsub : (univ.image (H.lab (i + 1))).biUnion S ⊆ univ.image (H.lab i) := by
    intro c hc
    obtain ⟨d, -, hcd⟩ := mem_biUnion.1 hc
    obtain ⟨x, -, rfl⟩ := mem_image.1 hcd
    exact mem_image_of_mem _ (mem_univ x)
  have hfib : ∀ d ∈ univ.image (H.lab (i + 1)), 2 ≤ (S d).card := by
    intro d hd
    obtain ⟨x, -, rfl⟩ := mem_image.1 hd
    obtain ⟨y, hy, hyx⟩ := H.two_children (htwo x)
    have hx : H.lab i x ∈ S (H.lab (i + 1) x) := mem_image.2 ⟨x, by simp, rfl⟩
    have hyS : H.lab i y ∈ S (H.lab (i + 1) x) := mem_image.2 ⟨y, by simp [hyx], rfl⟩
    have : ({H.lab i x, H.lab i y} : Finset ℕ) ⊆ S (H.lab (i + 1) x) := by
      intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · exact hx
      · rw [mem_singleton.1 hc]; exact hyS
    have := card_le_card this
    rwa [card_pair (Ne.symm hy)] at this
  have h1 := card_le_card hsub
  rw [card_biUnion hdisj] at h1
  have h2 : ∑ d ∈ univ.image (H.lab (i + 1)), 2 ≤ ∑ d ∈ univ.image (H.lab (i + 1)), (S d).card :=
    sum_le_sum hfib
  rw [sum_const, smul_eq_mul] at h2
  unfold ncomp
  linarith

lemma ncomp_pos [Fintype V] [DecidableEq V] [Nonempty V] (i : ℕ) : 0 < H.ncomp i := by
  unfold ncomp
  exact card_pos.2 ((univ_nonempty).image _)

/-- Once a single component is left it stays single. -/
lemma ncomp_succ_le_one [Fintype V] [DecidableEq V] {i : ℕ} (h : H.ncomp i ≤ 1) :
    H.ncomp (i + 1) ≤ 1 := by
  unfold ncomp at *
  rw [card_le_one] at *
  intro a ha b hb
  obtain ⟨x, -, rfl⟩ := mem_image.1 ha
  obtain ⟨y, -, rfl⟩ := mem_image.1 hb
  exact H.mono (h _ (mem_image_of_mem _ (mem_univ x)) _ (mem_image_of_mem _ (mem_univ y)))

/-- **Geometric decrease.** `ncomp i · 2^i ≤ n` until a single component is left. -/
theorem ncomp_mul_pow_le [Fintype V] [DecidableEq V] (i : ℕ) :
    H.ncomp i ≤ 1 ∨ H.ncomp i * 2 ^ i ≤ Fintype.card V := by
  induction i with
  | zero =>
    right
    unfold ncomp
    rw [pow_zero, mul_one]
    exact (card_image_le (s := (univ : Finset V)) (f := H.lab 0)).trans (by rw [card_univ])
  | succ i ih =>
    by_cases h1 : H.ncomp i ≤ 1
    · exact Or.inl (H.ncomp_succ_le_one h1)
    · have ih := ih.resolve_left h1
      have := H.two_mul_ncomp_le (i := i) (by omega)
      right
      rw [pow_succ]
      nlinarith [Nat.one_le_two_pow (n := i)]

/-- After `i` phases with `n < 2^i`, one component is left. -/
theorem ncomp_le_one [Fintype V] [DecidableEq V] [Nonempty V] {i : ℕ}
    (hi : Fintype.card V < 2 ^ i) : H.ncomp i ≤ 1 := by
  rcases H.ncomp_mul_pow_le i with h | h
  · exact h
  · have := H.ncomp_pos i
    nlinarith

/-- With a single component, all labels agree: `u` and `v` are merged. -/
lemma lab_eq_of_ncomp_le_one [Fintype V] [DecidableEq V] {i : ℕ} (h : H.ncomp i ≤ 1) (x y : V) :
    H.lab i x = H.lab i y := by
  unfold ncomp at h
  rw [card_le_one] at h
  exact h _ (mem_image_of_mem _ (mem_univ x)) _ (mem_image_of_mem _ (mem_univ y))

/-- **Size of the Borůvka tree.** Summed over all phases up to the first with a single
component, there are at most `2n` nodes. -/
theorem sum_ncomp_le [Fintype V] [DecidableEq V] (N : ℕ) (hN : ∀ i < N, 2 ≤ H.ncomp i) :
    ∑ i ∈ range (N + 1), H.ncomp i * 2 ^ N ≤ 2 ^ (N + 1) * Fintype.card V := by
  -- `ncomp i ≤ n / 2^i`, so `ncomp i · 2^N ≤ n · 2^(N-i)` and the sum is at most `n · 2^(N+1)`
  have hb : ∀ i ∈ range (N + 1), H.ncomp i * 2 ^ N ≤ Fintype.card V * 2 ^ (N - i) := by
    intro i hi
    rw [mem_range] at hi
    have hle : H.ncomp i * 2 ^ i ≤ Fintype.card V := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp only [pow_zero, mul_one, ncomp]
        exact (card_image_le (s := (univ : Finset V)) (f := H.lab 0)).trans (by rw [card_univ])
      · have h2 : 2 ≤ H.ncomp (i - 1) := hN (i - 1) (by omega)
        have : H.ncomp (i - 1) ≤ 1 ∨ H.ncomp (i - 1) * 2 ^ (i - 1) ≤ Fintype.card V :=
          H.ncomp_mul_pow_le (i - 1)
        have h3 := this.resolve_left (by omega)
        have h4 := H.two_mul_ncomp_le (i := i - 1) h2
        have hi1 : i - 1 + 1 = i := by omega
        rw [hi1] at h4
        have : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
        rw [this]
        nlinarith
    have : 2 ^ N = 2 ^ i * 2 ^ (N - i) := by rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hle
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum]
  have : ∑ i ∈ range (N + 1), 2 ^ (N - i) = ∑ i ∈ range (N + 1), 2 ^ i := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    congr 1; omega
  rw [this, Nat.geomSum_eq (le_refl 2)]
  have : 2 ^ (N + 1) - 1 ≤ 2 ^ (N + 1) := Nat.sub_le _ _
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (by simp)

end Hier

end

end ExactMinCut.Model.Programs.LinPM

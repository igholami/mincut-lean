import Mathlib
import ExactMinCut.Model.Programs.LinPM.PhaseMath
import ExactMinCut.Model.Programs.LinPM.King

/-!
# The iterated machine phases form a Borůvka hierarchy (`Hier`) of the input tree

Paper reference: §4 (linear-time tree path minima via King's reduction, [DRT1992,
BuchsbaumEtAl2008]). This file connects the machine phase (`LinPM/TreePhase.lean`, mathematics in
`LinPM/PhaseMath.lean`) with King's theorem (`LinPM/King.lean`).

**Input.** A tree in topological numbering `IsTree n P0` with weights `R0` (real memory),
as a `RootedTree (Fin n)` (`treeOf`, root `0`, parent `P0`).

**Iteration.** `fo i` is the forest after `i` phases (`fo 0 = (n, P0, R0)`,
`fo (i + 1) = phase (fo i)`, exactly what `phaseProg` writes at `NP` / `NW`); `labI i x` is the
phase-`i` label of the input vertex `x` (`labI (i + 1) x = labF (labI i x)`, the label array `LB`
of phase `i` composed); `origI i c` is the input vertex whose tree edge is the edge `c — P c` of
the phase-`i` forest.

**Invariant** (`Inv`, `inv_all`): every `fo i` is a tree in topological numbering; labels are in
range and the root is labelled `0`; for `0 < c < k_i` the input edge `origI i c` has phase-`i`
labels `c` and `P_i c` at its ends and weight `R_i c`; and every input edge whose ends have
different phase-`i` labels is `origI i` of its lower end's label.

**Main result: `machHier`**, a `Hier (treeOf hT) R0` with `lab i x = labI i x` and the chosen
edge `sel i x = origI i (best_i (labI i x) − 1)`, i.e. the edge the machine's `best` array
selects. Hence `Hier.king` / `Hier.king_min` apply to the Borůvka tree written by the machine
(`machine_king`): path minima of the input tree equal those of the machine's Borůvka tree.
-/

namespace ExactMinCut.Model.Programs.LinPM

open ExactMinCut.Graph ExactMinCut.Model.Programs.Boruvka Finset

noncomputable section

/-! ### The input tree as a rooted tree -/

/-- The depth in a topologically numbered tree. -/
def dep (P0 : ℕ → ℕ) (x : ℕ) : ℕ := if _h : P0 x < x then dep P0 (P0 x) + 1 else 0
termination_by x
decreasing_by exact _h

/-- The input tree as a `RootedTree (Fin n)`, rooted at `0`. -/
def treeOf {n : ℕ} {P0 : ℕ → ℕ} (hT : IsTree n P0) : RootedTree (Fin n) where
  root := ⟨0, hT.pos⟩
  parent x := ⟨P0 x, lt_of_le_of_lt (hT.le x.2) x.2⟩
  depth x := dep P0 x
  parent_root := Fin.ext hT.root
  depth_parent v hv := by
    have hv0 : 0 < (v : ℕ) := by
      rcases Nat.eq_zero_or_pos (v : ℕ) with h | h
      · exact absurd (Fin.ext h) hv
      · exact h
    have hlt := hT.lt v v.2 hv0
    show dep P0 (P0 v) + 1 = dep P0 v
    conv_rhs => rw [dep]
    simp [hlt]

/-! ### The iteration -/

section Iter

variable (n : ℕ) (P0 : ℕ → ℕ) (R0 : ℕ → ℝ)

/-- The forest after `i` phases. -/
def fo : ℕ → Fo
  | 0 => ⟨n, P0, R0⟩
  | i + 1 => phase (fo i)

/-- The phase-`i` label of an input vertex. -/
def labI : ℕ → ℕ → ℕ
  | 0, x => x
  | i + 1, x => labF (fo n P0 R0 i).P (fo n P0 R0 i).B (labI i x)

/-- The input vertex whose edge is the edge `c — P c` of the phase-`i` forest. -/
def origI : ℕ → ℕ → ℕ
  | 0, c => c
  | i + 1, c => origI i (tp (fo n P0 R0 i).k (fo n P0 R0 i).P (fo n P0 R0 i).B c)

/-- The invariant of the iteration. -/
structure Inv (i : ℕ) : Prop where
  tree : IsTree (fo n P0 R0 i).k (fo n P0 R0 i).P
  lab_lt : ∀ x < n, labI n P0 R0 i x < (fo n P0 R0 i).k
  lab_zero : labI n P0 R0 i 0 = 0
  orig : ∀ c < (fo n P0 R0 i).k, 0 < c → origI n P0 R0 i c < n ∧ 0 < origI n P0 R0 i c ∧
    labI n P0 R0 i (origI n P0 R0 i c) = c ∧
    labI n P0 R0 i (P0 (origI n P0 R0 i c)) = (fo n P0 R0 i).P c ∧
    (fo n P0 R0 i).R c = R0 (origI n P0 R0 i c)
  cross : ∀ g < n, 0 < g → labI n P0 R0 i g = labI n P0 R0 i (P0 g) ∨
    (origI n P0 R0 i (labI n P0 R0 i g) = g ∧ 0 < labI n P0 R0 i g)

variable {n P0 R0}

lemma inv_zero (hT : IsTree n P0) : Inv n P0 R0 0 :=
  ⟨hT, fun _ hx => hx, rfl, fun _ hc hc0 => ⟨hc, hc0, rfl, rfl, rfl⟩,
    fun _ _ hg0 => Or.inr ⟨rfl, hg0⟩⟩

lemma inv_succ {i : ℕ} (I : Inv n P0 R0 i) : Inv n P0 R0 (i + 1) := by
  set F := fo n P0 R0 i with hF
  have hfo : fo n P0 R0 (i + 1) = phase F := rfl
  have hlab : ∀ x, labI n P0 R0 (i + 1) x = labF F.P F.B (labI n P0 R0 i x) := fun _ => rfl
  have horig : ∀ c, origI n P0 R0 (i + 1) c = origI n P0 R0 i (tp F.k F.P F.B c) := fun _ => rfl
  have hT : IsTree F.k F.P := I.tree
  refine ⟨?_, fun x hx => ?_, ?_, fun c hc hc0 => ?_, fun g hg hg0 => ?_⟩
  · rw [hfo]; exact phase_isTree hT
  · rw [hlab, hfo]; exact labF_lt F.B hT (I.lab_lt x hx)
  · rw [hlab, I.lab_zero]; exact labF_zero F.B hT
  · rw [hfo] at hc ⊢
    obtain ⟨h1, h2, h3⟩ := tp_spec (k := F.k) F.B hc
    set x := tp F.k F.P F.B c with hx
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · rw [h] at h3; simp [cntF] at h3; omega
      · exact h
    obtain ⟨o1, o2, o3, o4, o5⟩ := I.orig x h1 hx0
    refine ⟨by rw [horig]; exact o1, by rw [horig]; exact o2, ?_, ?_, ?_⟩
    · rw [horig, hlab, o3, labF_top h2, h3]
    · rw [horig, hlab, o4]; rfl
    · rw [horig, ← o5]; rfl
  · rcases I.cross g hg hg0 with h | ⟨ho, hd0⟩
    · left; rw [hlab, hlab, h]
    · set d := labI n P0 R0 i g with hd
      have hdk : d < F.k := I.lab_lt g hg
      obtain ⟨-, -, -, o4, -⟩ := I.orig d hdk hd0
      rw [ho] at o4
      by_cases ht : topF F.P F.B d
      · right
        refine ⟨?_, ?_⟩
        · rw [horig, hlab, ← hd, labF_top ht, tp_of_top F.B hdk ht, ho]
        · rw [hlab, ← hd, labF_top ht]; exact cntF_pos_of_pos F.B hT hd0
      · left
        rw [hlab, hlab, ← hd, labF_nontop ht (hT.lt d hdk hd0), o4]

/-- **The invariant holds at every phase.** -/
theorem inv_all (hT : IsTree n P0) : ∀ i, Inv n P0 R0 i
  | 0 => inv_zero hT
  | i + 1 => inv_succ (inv_all hT i)

end Iter

/-! ### The hierarchy -/

section HierSec

variable {n : ℕ} {P0 : ℕ → ℕ} (R0 : ℕ → ℝ) (hT : IsTree n P0)

/-- Phase-`i` labels on the vertex type. -/
def labV (P0 : ℕ → ℕ) (R0 : ℕ → ℝ) (i : ℕ) (z : Fin n) : ℕ := labI n P0 R0 i z

/-- The edge chosen by the phase-`i` component of `x`: the machine's `best` entry. -/
def selI (i : ℕ) (x : Fin n) : Fin n :=
  if h : origI n P0 R0 i ((fo n P0 R0 i).B (labI n P0 R0 i x) - 1) < n then ⟨_, h⟩
  else ⟨0, hT.pos⟩

variable {R0 hT}

lemma cross_iff {i : ℕ} {x g : Fin n} :
    Cross (treeOf hT) (labV P0 R0 i) x g ↔
      ¬(labI n P0 R0 i g = labI n P0 R0 i x ↔ labI n P0 R0 i (P0 g) = labI n P0 R0 i x) :=
  Iff.rfl

/-- A crossing edge is the edge of a contracted node at the component. -/
lemma crossing_edge {i : ℕ} (I : Inv n P0 R0 i) {x g : Fin n}
    (h : Cross (treeOf hT) (labV P0 R0 i) x g) :
    labI n P0 R0 i g < (fo n P0 R0 i).k ∧ 0 < labI n P0 R0 i g ∧
      origI n P0 R0 i (labI n P0 R0 i g) = g ∧
      AtV (fun c => c) (fo n P0 R0 i).P (labI n P0 R0 i g) (labI n P0 R0 i x) ∧
      (fo n P0 R0 i).R (labI n P0 R0 i g) = R0 g := by
  rw [cross_iff] at h
  have hne : labI n P0 R0 i g ≠ labI n P0 R0 i (P0 g) := by
    intro he; rw [he] at h; exact h Iff.rfl
  have hg0 : 0 < (g : ℕ) := by
    rcases Nat.eq_zero_or_pos (g : ℕ) with h0 | h0
    · rw [h0, hT.root] at hne; exact absurd rfl hne
    · exact h0
  rcases I.cross g g.2 hg0 with he | ⟨ho, hd0⟩
  · exact absurd he hne
  have hdk := I.lab_lt g g.2
  obtain ⟨-, -, -, o4, o5⟩ := I.orig _ hdk hd0
  rw [ho] at o4 o5
  refine ⟨hdk, hd0, ho, ⟨?_, ?_⟩, o5⟩
  · show labI n P0 R0 i g ≠ (fo n P0 R0 i).P (labI n P0 R0 i g)
    rw [← o4]; exact hne
  · rw [← o4]; tauto

/-- An edge of a contracted node at the component crosses it. -/
lemma edge_cross {i : ℕ} (I : Inv n P0 R0 i) {x : Fin n} {j : ℕ} (hj : j < (fo n P0 R0 i).k)
    (hat : AtV (fun c => c) (fo n P0 R0 i).P j (labI n P0 R0 i x)) :
    ∃ h : origI n P0 R0 i j < n, Cross (treeOf hT) (labV P0 R0 i) x ⟨_, h⟩ ∧
      labI n P0 R0 i (origI n P0 R0 i j) = j ∧
      labI n P0 R0 i (P0 (origI n P0 R0 i j)) = (fo n P0 R0 i).P j := by
  obtain ⟨hne, hjx⟩ := hat
  have hj0 : 0 < j := I.tree.pos_of_ne (Ne.symm hne)
  obtain ⟨o1, -, o3, o4, -⟩ := I.orig j hj hj0
  refine ⟨o1, ?_, o3, o4⟩
  rw [cross_iff]
  show ¬(labI n P0 R0 i (origI n P0 R0 i j) = _ ↔ labI n P0 R0 i (P0 (origI n P0 R0 i j)) = _)
  rw [o3, o4]
  have hne' : j ≠ (fo n P0 R0 i).P j := hne
  rcases hjx with h | h
  · rw [← h]; exact fun H => hne' (H.1 rfl).symm
  · rw [← h]; exact fun H => hne' (H.2 rfl)

/-- The machine's choice for a component that is crossed. -/
lemma sel_spec {i : ℕ} (I : Inv n P0 R0 i) {x : Fin n}
    (hex : ∃ g, Cross (treeOf hT) (labV P0 R0 i) x g) :
    ∃ j < (fo n P0 R0 i).k, (fo n P0 R0 i).B (labI n P0 R0 i x) = j + 1 ∧
      AtV (fun c => c) (fo n P0 R0 i).P j (labI n P0 R0 i x) ∧
      (∀ j' < (fo n P0 R0 i).k, AtV (fun c => c) (fo n P0 R0 i).P j' (labI n P0 R0 i x) →
        (fo n P0 R0 i).R j' ≤ (fo n P0 R0 i).R j) ∧
      ((selI R0 hT i x : Fin n) : ℕ) = origI n P0 R0 i j := by
  obtain ⟨g, hg⟩ := hex
  obtain ⟨hdk, -, -, hat, -⟩ := crossing_edge I hg
  rcases bestP_spec (EU := fun c => c) (EV := (fo n P0 R0 i).P) (R := (fo n P0 R0 i).R)
      (fo n P0 R0 i).k (labI n P0 R0 i x) with ⟨-, hno⟩ | ⟨j, hj, hb, hat', hmax⟩
  · exact absurd hat (hno _ hdk)
  · have hb' : (fo n P0 R0 i).B (labI n P0 R0 i x) = j + 1 := hb
    obtain ⟨ho, -⟩ := edge_cross (hT := hT) I hj hat'
    refine ⟨j, hj, hb', hat', hmax, ?_⟩
    have ho' : origI n P0 R0 i ((fo n P0 R0 i).B (labI n P0 R0 i x) - 1) < n := by
      rw [hb', Nat.add_sub_cancel]; exact ho
    unfold selI
    simp only [ho', ↓reduceDIte]
    simp [hb']

lemma sel_cross' {i : ℕ} (I : Inv n P0 R0 i) {x : Fin n}
    (hex : ∃ g, Cross (treeOf hT) (labV P0 R0 i) x g) :
    Cross (treeOf hT) (labV P0 R0 i) x (selI R0 hT i x) := by
  obtain ⟨j, hj, -, hat, -, hs⟩ := sel_spec I hex
  obtain ⟨ho, hc, -⟩ := edge_cross (hT := hT) I hj hat
  have : selI R0 hT i x = ⟨origI n P0 R0 i j, ho⟩ := Fin.ext hs
  rw [this]; exact hc

lemma sel_max' {i : ℕ} (I : Inv n P0 R0 i) {x g : Fin n}
    (hg : Cross (treeOf hT) (labV P0 R0 i) x g) : R0 g ≤ R0 (selI R0 hT i x) := by
  obtain ⟨j, hj, -, hatj, hmax, hs⟩ := sel_spec I ⟨g, hg⟩
  obtain ⟨hdk, -, -, hat, hR⟩ := crossing_edge I hg
  have h1 := hmax _ hdk hat
  rw [hR] at h1
  have hj0 : 0 < j := I.tree.pos_of_ne (Ne.symm hatj.1)
  obtain ⟨-, -, -, -, o5⟩ := I.orig j hj hj0
  rw [hs, ← o5]; exact h1

/-- The edges joining phase-`i + 1` components (as in `Hier.step`). -/
def KI (i : ℕ) (g : Fin n) : Prop :=
  labV P0 R0 i g = labV P0 R0 i ((treeOf hT).parent g) ∨
    ∃ z, (∃ h, Cross (treeOf hT) (labV P0 R0 i) z h) ∧ selI R0 hT i z = g

/-- Joined by `K` implies the same next label. -/
lemma step_bwd {i : ℕ} (I : Inv n P0 R0 i) {x y : Fin n}
    (h : JoinedBy (treeOf hT) (KI (R0 := R0) (hT := hT) i) x y) :
    labI n P0 R0 (i + 1) x = labI n P0 R0 (i + 1) y := by
  induction h with
  | rel a b hab =>
    obtain ⟨hK, -, rfl⟩ := hab
    show labF _ _ (labI n P0 R0 i a) = labF _ _ (labI n P0 R0 i (P0 a))
    rcases hK with h | ⟨z, hz, hs⟩
    · have h' : labI n P0 R0 i a = labI n P0 R0 i (P0 a) := h
      rw [h']
    · obtain ⟨j, hj, hb, hat, -, hsj⟩ := sel_spec I hz
      obtain ⟨-, -, o3, o4⟩ := edge_cross (hT := hT) I hj hat
      have ha : (a : ℕ) = origI n P0 R0 i j := by rw [← hs]; exact hsj
      rw [ha, o3, o4]
      obtain ⟨hne, hjx⟩ := hat
      have hj0 : 0 < j := I.tree.pos_of_ne (Ne.symm hne)
      have hnt : ¬topF (fo n P0 R0 i).P (fo n P0 R0 i).B j := by
        rintro (h | h)
        · exact hne h.symm
        · rcases hjx with e | e
          · exact h (Or.inl (by have := hb; rw [← e] at this; exact this))
          · exact h (Or.inr (by rw [e]; exact hb))
      exact labF_nontop hnt (I.tree.lt j hj hj0)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Convexity of the phase-`i` components. -/
def Conv (i : ℕ) : Prop :=
  ∀ x y : Fin n, labI n P0 R0 i x = labI n P0 R0 i y →
    ∀ g, OnPath (treeOf hT) x y g → labI n P0 R0 i g = labI n P0 R0 i (P0 g)

lemma same_joined {i : ℕ} (hc : Conv (R0 := R0) (hT := hT) i) {x y : Fin n}
    (h : labI n P0 R0 i x = labI n P0 R0 i y) :
    JoinedBy (treeOf hT) (KI (R0 := R0) (hT := hT) i) x y :=
  joined_of_path fun g hg => Or.inl (hc x y h g hg)

include hT in
/-- A representative of every phase-`i` node. -/
lemma rep {i : ℕ} (I : Inv n P0 R0 i) {b : ℕ} (hb : b < (fo n P0 R0 i).k) :
    ∃ z : Fin n, labI n P0 R0 i z = b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · exact ⟨⟨0, hT.pos⟩, I.lab_zero⟩
  · obtain ⟨o1, -, o3, -, -⟩ := I.orig b hb hb0
    exact ⟨⟨_, o1⟩, o3⟩

lemma lift_joined {i : ℕ} (I : Inv n P0 R0 i) (hc : Conv (R0 := R0) (hT := hT) i) {a b : ℕ}
    (h : Relation.EqvGen (SE (fo n P0 R0 i).k (fo n P0 R0 i).P (fo n P0 R0 i).B) a b) :
    ∀ x y : Fin n, labI n P0 R0 i x = a → labI n P0 R0 i y = b →
      JoinedBy (treeOf hT) (KI (R0 := R0) (hT := hT) i) x y := by
  induction h with
  | rel a b hab =>
    intro x y hx hy
    obtain ⟨ha, hnt, rfl⟩ := hab
    have hne : (fo n P0 R0 i).P a ≠ a := fun h => hnt (Or.inl h)
    have ha0 : 0 < a := I.tree.pos_of_ne hne
    obtain ⟨o1, o2, o3, o4, -⟩ := I.orig a ha ha0
    set g : Fin n := ⟨_, o1⟩
    have hg : labI n P0 R0 i g = a := o3
    have hpg : labI n P0 R0 i ((treeOf hT).parent g) = (fo n P0 R0 i).P a := o4
    have hgr : g ≠ (treeOf hT).root := fun h => by
      have := congrArg Fin.val h; simp [treeOf, g] at this; omega
    -- the edge `g` is in `K`
    have hK : KI (R0 := R0) (hT := hT) i g := by
      right
      have hcr : ∀ z : Fin n, (labI n P0 R0 i z = a ∨ labI n P0 R0 i z = (fo n P0 R0 i).P a) →
          Cross (treeOf hT) (labV P0 R0 i) z g := by
        intro z hz
        rw [cross_iff]
        show ¬(labI n P0 R0 i g = _ ↔ labI n P0 R0 i ((treeOf hT).parent g) = _)
        rw [hg, hpg]
        rcases hz with e | e <;> rw [e]
        · exact fun H => hne (H.1 rfl)
        · exact fun H => hne (H.2 rfl).symm
      have hsel : ∀ z : Fin n, (fo n P0 R0 i).B (labI n P0 R0 i z) = a + 1 → selI R0 hT i z = g := by
        intro z hz
        apply Fin.ext
        unfold selI
        have : origI n P0 R0 i ((fo n P0 R0 i).B (labI n P0 R0 i z) - 1) < n := by
          rw [hz, Nat.add_sub_cancel]; exact o1
        simp only [this, ↓reduceDIte]
        simp [hz, g]
      have hnt2 : (fo n P0 R0 i).B a = a + 1 ∨ (fo n P0 R0 i).B ((fo n P0 R0 i).P a) = a + 1 := by
        unfold topF at hnt; tauto
      rcases hnt2 with e | e
      · exact ⟨g, ⟨g, hcr g (Or.inl hg)⟩, hsel g (by rw [hg]; exact e)⟩
      · exact ⟨(treeOf hT).parent g, ⟨g, hcr _ (Or.inr hpg)⟩, hsel _ (by rw [hpg]; exact e)⟩
    refine Relation.EqvGen.trans _ _ _ (same_joined hc (hx.trans hg.symm)) ?_
    refine Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel g ((treeOf hT).parent g) ⟨hK, hgr, rfl⟩) ?_
    exact same_joined hc (hpg.trans hy.symm)
  | refl a =>
    intro x y hx hy
    exact same_joined hc (by rw [hx, hy])
  | symm a b _ ih =>
    intro x y hx hy
    exact Relation.EqvGen.symm _ _ (ih y x hy hx)
  | trans a b c h1 _ ih1 ih2 =>
    intro x y hx hy
    have hzb : ∃ z : Fin n, labI n P0 R0 i z = b := by
      rcases se_bound _ I.tree h1 with e | ⟨-, hb⟩
      · exact ⟨x, by rw [hx, e]⟩
      · exact rep (hT := hT) I hb
    obtain ⟨z, hz⟩ := hzb
    exact Relation.EqvGen.trans _ _ _ (ih1 x z hx hz) (ih2 z y hz hy)

lemma step_fwd {i : ℕ} (I : Inv n P0 R0 i) (hc : Conv (R0 := R0) (hT := hT) i) {x y : Fin n}
    (h : labI n P0 R0 (i + 1) x = labI n P0 R0 (i + 1) y) :
    JoinedBy (treeOf hT) (KI (R0 := R0) (hT := hT) i) x y := by
  have h' := (labF_eq_iff _ I.tree (I.lab_lt x x.2) (I.lab_lt y y.2)).1 h
  exact lift_joined I hc h' x y rfl rfl

lemma conv_all : ∀ i, Conv (R0 := R0) (hT := hT) i
  | 0 => fun x y h g hg => by
    have : x = y := Fin.ext h
    subst this
    exact absurd hg onPath_self
  | i + 1 => fun x y h g hg => by
    have I := inv_all (R0 := R0) hT i
    have hj := step_fwd I (conv_all i) h
    have hK := path_sub_of_joined hj g hg
    exact step_bwd I (Relation.EqvGen.rel _ _ ⟨hK, onPath_ne_root hg, rfl⟩)

/-- **The machine's iterated phases form a Borůvka hierarchy of the input tree.** -/
def machHier : Hier (treeOf hT) (fun g : Fin n => R0 g) where
  lab := labV P0 R0
  sel := selI R0 hT
  lab_zero x y h := Fin.ext h
  sel_congr i x y h := by
    have h' : labI n P0 R0 i x = labI n P0 R0 i y := h
    unfold selI; simp only [h']
  sel_cross i x hex := sel_cross' (inv_all hT i) hex
  sel_max i x g hg := sel_max' (inv_all hT i) hg
  step i x y := ⟨fun h => step_fwd (inv_all hT i) (conv_all i) h,
    fun h => step_bwd (inv_all hT i) h⟩

/-- **King's theorem for the machine-built Borůvka tree.** For weights injective on the tree
edges, some edge of the input tree path of `u, v` has weight `≤ t` iff some edge of the machine's
Borůvka-tree path does (the edges `selI j u`, `selI j v` below the merge phase `L`). -/
theorem machine_king (hinj : ∀ g h : Fin n, g ≠ (treeOf hT).root → h ≠ (treeOf hT).root →
      R0 g = R0 h → g = h)
    {u v : Fin n} {L : ℕ} (hL : labI n P0 R0 L u = labI n P0 R0 L v)
    (hmin : ∀ j < L, labI n P0 R0 j u ≠ labI n P0 R0 j v) (t : ℝ) :
    (∃ g, OnPath (treeOf hT) u v g ∧ R0 g ≤ t) ↔
      ∃ j < L, R0 (selI R0 hT j u) ≤ t ∨ R0 (selI R0 hT j v) ≤ t :=
  (machHier (R0 := R0) (hT := hT)).king hinj hL hmin t

end HierSec

end

end ExactMinCut.Model.Programs.LinPM

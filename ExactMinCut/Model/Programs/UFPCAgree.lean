import Mathlib
import ExactMinCut.Model.Programs.UFPathCompress

/-!
# Union–find forests that agree on `[0, n)`

Everything about a forest of `Model/Programs/UFPathCompress.lean` on the elements `< n` depends only
on the parent and rank values below `n`. When several forests share one memory (the `K` partitions
of the process, `Section09/ProcessProgramPC.lean`), each forest read from memory agrees with the
intended one only below `n`; this file transfers every notion along such an agreement.

* `rt_agree`, `path_agree`, `comp_agree`: roots, paths and compression agree.
* `valid_agree`, `inv_agree`: the invariants transfer.
* `Phi_agree`, `Lam_agree`: the potentials coincide.
* `opCost_agree`, `step_agree`: one operation has the same cost, and its results agree.
-/

namespace ExactMinCut.Model.Programs.UFPC

open Finset

/-- Agreement on `[0, n)`. -/
def Agree (n : ℕ) (f g : ℕ → ℕ) : Prop := ∀ z < n, f z = g z

variable {n : ℕ} {P P' R R' : ℕ → ℕ}

lemma Agree.symm (h : Agree n P P') : Agree n P' P := fun z hz => (h z hz).symm

lemma root_agree (V : Valid n P R) (h : Agree n P P') :
    ∀ f x, x < n → root P f x = root P' f x := by
  intro f
  induction f with
  | zero => intro x _; rfl
  | succ f ih =>
    intro x hx
    simp only [root, h x hx]
    split_ifs
    · rfl
    · rw [← h x hx]; exact ih _ (V.lt x hx)

lemma up_agree (V : Valid n P R) (h : Agree n P P') :
    ∀ f x, x < n → up P f x = up P' f x := by
  intro f
  induction f with
  | zero => intro x _; rfl
  | succ f ih =>
    intro x hx
    simp only [up, h x hx]
    split_ifs
    · rfl
    · rw [← h x hx, ih _ (V.lt x hx)]

lemma rt_agree (V : Valid n P R) (h : Agree n P P') {x : ℕ} (hx : x < n) :
    rt n P x = rt n P' x := root_agree V h n x hx

lemma path_agree (V : Valid n P R) (h : Agree n P P') {x : ℕ} (hx : x < n) :
    path n P x = path n P' x := up_agree V h n x hx

lemma valid_agree (V : Valid n P R) (hP : Agree n P P') (hR : Agree n R R') : Valid n P' R' := by
  refine ⟨fun x hx => ?_, fun x hx hne => ?_, fun x hx => ?_⟩
  · rw [← hP x hx]; exact V.lt x hx
  · rw [← hP x hx] at hne ⊢
    rw [← hR x hx, ← hR _ (V.lt x hx)]
    exact V.rank x hx hne
  · rw [← hR x hx]; exact V.rbound x hx

lemma cls_agree (V : Valid n P R) (h : Agree n P P') (r : ℕ) : cls n P r = cls n P' r := by
  ext y
  simp only [cls, mem_filter, mem_range]
  constructor
  · rintro ⟨hy, e⟩; exact ⟨hy, (rt_agree V h hy).symm.trans e⟩
  · rintro ⟨hy, e⟩; exact ⟨hy, (rt_agree V h hy).trans e⟩

lemma inv_agree {D : ℕ → Finset ℕ} (I : Inv n P R D) (hP : Agree n P P') (hR : Agree n R R') :
    Inv n P' R' D := by
  have V := I.toValid
  refine ⟨valid_agree V hP hR, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy hRe => ?_⟩
  · rw [← hR x hx]; exact I.dsize x hx
  · rw [← cls_agree V hP, ← rt_agree V hP hx]; exact I.dsub x hx
  · rw [← hR x hx, ← hR y hy] at hRe; exact I.ddisj x hx y hy hxy hRe

lemma comp_agree (V : Valid n P R) (h : Agree n P P') {x : ℕ} (hx : x < n) :
    Agree n (comp n P x) (comp n P' x) := by
  intro z hz
  simp only [comp, path_agree V h hx, rt_agree V h hx, h z hz]

lemma Phi_agree (V : Valid n P R) (hP : Agree n P P') (hR : Agree n R R') :
    Phi n P R = Phi n P' R' := by
  unfold Phi
  refine sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  simp only [phi, hP y hy, hR y hy]
  by_cases hp : P' y = y
  · simp [hp]
  · rw [← hP y hy, hR _ (V.lt y hy)]

lemma Lam_agree (hP : Agree n P P') (hR : Agree n R R') : Lam n P R = Lam n P' R' := by
  unfold Lam
  refine sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  simp only [lam, hP y hy, hR y hy]

lemma opCost_agree (V : Valid n P R) (hP : Agree n P P') {op : Op} (hop : OpOK n op) :
    opCost n (P, R) op = opCost n (P', R') op := by
  cases op with
  | find x => exact congrArg List.length (path_agree V hP hop)
  | union x y =>
    obtain ⟨hx, hy⟩ := hop
    simp only [opCost]
    rw [path_agree V hP hx,
      path_agree (valid_comp V hx) (comp_agree V hP hx) hy]

lemma link_agree (hP : Agree n P P') (hR : Agree n R R') {a b : ℕ} (ha : a < n) (hb : b < n) :
    Agree n (link P R a b).1 (link P' R' a b).1 ∧ Agree n (link P R a b).2 (link P' R' a b).2 := by
  have e : (R a ≤ R b) ↔ (R' a ≤ R' b) := by rw [hR a ha, hR b hb]
  unfold link link1
  by_cases h : R a ≤ R b
  · have h' : R' a ≤ R' b := e.1 h
    simp only [h', ↓reduceIte, hR a ha, hR b hb]
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · simp only [Function.update_apply, hP z hz]
    · split_ifs <;> simp only [Function.update_apply, hR z hz]
  · have h' : ¬ R' a ≤ R' b := fun h'' => h (e.2 h'')
    simp only [h', ↓reduceIte, hR a ha, hR b hb]
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · simp only [Function.update_apply, hP z hz]
    · split_ifs <;> simp only [Function.update_apply, hR z hz]

/-- **One operation on agreeing forests gives agreeing forests.** -/
lemma step_agree (V : Valid n P R) (hP : Agree n P P') (hR : Agree n R R') {op : Op}
    (hop : OpOK n op) :
    Agree n (step n (P, R) op).1 (step n (P', R') op).1 ∧
      Agree n (step n (P, R) op).2 (step n (P', R') op).2 := by
  cases op with
  | find x => exact ⟨comp_agree V hP hop, hR⟩
  | union x y =>
    obtain ⟨hx, hy⟩ := hop
    have V1 := valid_comp V hx
    have h1 := comp_agree V hP hx
    have h2 := comp_agree V1 h1 hy
    have hrx := rt_agree V hP hx
    have hry := rt_agree V hP hy
    simp only [step, hrx, hry]
    split_ifs
    · exact ⟨h2, hR⟩
    · exact link_agree h2 hR (rt_lt (valid_agree V hP hR) hx) (rt_lt (valid_agree V hP hR) hy)

end ExactMinCut.Model.Programs.UFPC

import Mathlib
import ExactMinCut.Model.Programs.LinPM.TreePhase

/-!
# One Borůvka phase on a tree: tops, contracted tree, halving, connectivity

Paper reference: §4 (linear-time tree path minima, [DRT1992, BuchsbaumEtAl2008]); the mathematics
of the machine phase `LinPM/TreePhase.lean` (`phaseProg`) when its input is a **tree** in
topological numbering (`IsTree k P`: `P 0 = 0`, `P x < x` for `0 < x < k`).

With `B = bstP k P R` the `best` array of the phase (`Boruvka.bestP` with edges `c — P c`):

* `top_zero`, `cntF_pos`, `cntF_lt_of_top`, `top_inj`: the tops are numbered injectively by
  `cntF`, the root is the top numbered `0`;
* `tp`, `tp_spec`, `tp_of_top`: the top numbered `c` (`c < cntF k`);
* `phase`: the contracted tree (`k' = cntF k` nodes, parent `labF (P (tp c))`, weight
  `R (tp c)`), which is what `phaseProg` writes at `NP` / `NW` (`phase_outputs`);
  **`phase_isTree`**: it is again a tree in topological numbering;
* **`two_mul_cntF_le`**: for `k ≥ 2` the number of nodes at least halves, `2 k' ≤ k` (each top
  `x` owns the non-top `best x − 1`, a child of `x` selected by `x`);
* **`labF_eq_iff`**: two nodes get the same new label iff they are joined by selected edges
  (`SE`: non-top `a` with its parent `P a`).
-/

namespace ExactMinCut.Model.Programs.LinPM

open ExactMinCut.Model.Programs.Boruvka Finset

noncomputable section

/-- A tree on `0, …, k − 1` in topological numbering, rooted at `0`. -/
structure IsTree (k : ℕ) (P : ℕ → ℕ) : Prop where
  pos : 0 < k
  root : P 0 = 0
  lt : ∀ x < k, 0 < x → P x < x

/-- The `best` array of a phase on edges `c — P c`. -/
def bstP (k : ℕ) (P : ℕ → ℕ) (R : ℕ → ℝ) : ℕ → ℕ := bestP (fun c => c) P R k

section Phase

variable {k : ℕ} {P : ℕ → ℕ} {R : ℕ → ℝ}

lemma IsTree.le (hT : IsTree k P) {x : ℕ} (hx : x < k) : P x ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · rw [hT.root]
  · exact (hT.lt x hx h).le

lemma IsTree.ne_of_pos (hT : IsTree k P) {x : ℕ} (hx : x < k) (h : 0 < x) : P x ≠ x :=
  (hT.lt x hx h).ne

lemma IsTree.pos_of_ne (hT : IsTree k P) {x : ℕ} (h : P x ≠ x) : 0 < x := by
  rcases Nat.eq_zero_or_pos x with rfl | h'
  · exact absurd hT.root h
  · exact h'

variable (B : ℕ → ℕ)

lemma top_zero (hT : IsTree k P) : topF P B 0 := Or.inl hT.root

lemma cntF_lt_of_top {x y : ℕ} (hx : topF P B x) (hxy : x < y) : cntF P B x < cntF P B y := by
  have h1 := cntF_succ (P := P) (B := B) x
  simp only [hx, ↓reduceIte] at h1
  have := cntF_mono (P := P) (B := B) (show x + 1 ≤ y by omega)
  omega

lemma top_inj {x y : ℕ} (hx : topF P B x) (hy : topF P B y) (h : cntF P B x = cntF P B y) :
    x = y := by
  rcases lt_trichotomy x y with hl | rfl | hl
  · exact absurd h (cntF_lt_of_top B hx hl).ne
  · rfl
  · exact absurd h.symm (cntF_lt_of_top B hy hl).ne

lemma cntF_pos (hT : IsTree k P) : 0 < cntF P B k := by
  have := cntF_lt_of_top B (top_zero B hT) hT.pos
  simpa [cntF] using this

lemma cntF_pos_of_pos (hT : IsTree k P) {x : ℕ} (hx : 0 < x) : 0 < cntF P B x := by
  have := cntF_lt_of_top B (top_zero B hT) hx
  simpa [cntF] using this

lemma exists_top {c : ℕ} : ∀ {j : ℕ}, c < cntF P B j → ∃ x < j, topF P B x ∧ cntF P B x = c
  | 0, h => by simp [cntF] at h
  | j + 1, h => by
    rw [cntF_succ] at h
    by_cases hc : c < cntF P B j
    · obtain ⟨x, hx, ht, he⟩ := exists_top hc
      exact ⟨x, by omega, ht, he⟩
    · by_cases htj : topF P B j
      · simp only [htj, ↓reduceIte] at h
        exact ⟨j, by omega, htj, by omega⟩
      · simp only [htj, ↓reduceIte] at h
        omega

open Classical in
/-- The top numbered `c`. -/
def tp (k : ℕ) (P B : ℕ → ℕ) (c : ℕ) : ℕ :=
  if h : ∃ x, x < k ∧ topF P B x ∧ cntF P B x = c then Nat.find h else 0

lemma tp_spec {c : ℕ} (hc : c < cntF P B k) :
    tp k P B c < k ∧ topF P B (tp k P B c) ∧ cntF P B (tp k P B c) = c := by
  classical
  obtain ⟨x, hx, ht, he⟩ := exists_top B hc
  have h : ∃ x, x < k ∧ topF P B x ∧ cntF P B x = c := ⟨x, hx, ht, he⟩
  have := Nat.find_spec h
  unfold tp
  simp only [h, ↓reduceDIte]
  exact this

lemma tp_of_top {x : ℕ} (hx : x < k) (ht : topF P B x) : tp k P B (cntF P B x) = x := by
  have hc : cntF P B x < cntF P B k := cntF_lt_of_top B ht hx
  obtain ⟨-, h2, h3⟩ := tp_spec (k := k) B hc
  exact top_inj B h2 ht h3

/-- Labels of nodes are below the number of tops. -/
lemma labF_lt (hT : IsTree k P) {x : ℕ} (hx : x < k) : labF P B x < cntF P B k :=
  labF_lt_cntF (fun y hy => hT.le (by omega)) hx

lemma labF_zero (hT : IsTree k P) : labF P B 0 = 0 := by
  rw [labF_top (top_zero B hT)]; simp [cntF]

end Phase

/-! ### The contracted tree -/

/-- A weighted forest on `0, …, k − 1`. -/
structure Fo where
  k : ℕ
  P : ℕ → ℕ
  R : ℕ → ℝ

/-- The `best` array of the phase on `F`. -/
def Fo.B (F : Fo) : ℕ → ℕ := bstP F.k F.P F.R

/-- **The contracted tree** written by one phase. -/
def phase (F : Fo) : Fo where
  k := cntF F.P F.B F.k
  P := fun c => labF F.P F.B (F.P (tp F.k F.P F.B c))
  R := fun c => F.R (tp F.k F.P F.B c)

/-- **The contracted tree is a tree in topological numbering.** -/
theorem phase_isTree {F : Fo} (hT : IsTree F.k F.P) : IsTree (phase F).k (phase F).P := by
  refine ⟨cntF_pos F.B hT, ?_, fun c hc hc0 => ?_⟩
  · show labF F.P F.B (F.P (tp F.k F.P F.B 0)) = 0
    have h0 : tp F.k F.P F.B 0 = 0 := by
      have := tp_of_top (k := F.k) F.B hT.pos (top_zero F.B hT)
      simpa [cntF] using this
    rw [h0, hT.root, labF_zero F.B hT]
  · show labF F.P F.B (F.P (tp F.k F.P F.B c)) < c
    obtain ⟨h1, h2, h3⟩ := tp_spec (k := F.k) F.B hc
    set x := tp F.k F.P F.B c
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · rw [h] at h3; simp [cntF] at h3; omega
      · exact h
    have := labF_parent_lt (P := F.P) (B := F.B) (fun y hy => hT.le (by omega)) h2
      (hT.lt x h1 hx0)
    rw [labF_top h2, h3] at this
    exact this

/-! ### Halving -/

section Halving

variable {k : ℕ} {P : ℕ → ℕ} {R : ℕ → ℝ}

/-- A top has a selected incident edge, which is a non-top child. -/
lemma top_child (hT : IsTree k P) (hk : 2 ≤ k) {x : ℕ} (hx : x < k)
    (ht : topF P (bstP k P R) x) :
    ∃ j < k, bstP k P R x = j + 1 ∧ P j = x ∧ ¬topF P (bstP k P R) j := by
  rcases bestP_spec (EU := fun c => c) (EV := P) (R := R) k x with ⟨-, hno⟩ | ⟨j, hj, hb, hat, -⟩
  · exfalso
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · have h1 := hT.lt 1 (by omega) one_pos
      exact hno 1 (by omega) ⟨by dsimp only; omega, Or.inr (by omega)⟩
    · exact hno x hx ⟨(hT.ne_of_pos hx hx0).symm, Or.inl rfl⟩
  · obtain ⟨hne, hjx⟩ := hat
    have hb' : bstP k P R x = j + 1 := hb
    rcases hjx with hjx | hjx
    · -- `j = x`: then `x`'s own edge is selected by `x`, so `x` is not a top
      exfalso
      subst hjx
      rcases ht with h | h
      · exact hne h.symm
      · exact h (Or.inl hb')
    · refine ⟨j, hj, hb', hjx, ?_⟩
      rintro (h | h)
      · exact hne h.symm
      · exact h (Or.inr (by rw [hjx]; exact hb'))

/-- **Halving.** For a tree with at least two nodes, a phase leaves at most half as many. -/
theorem two_mul_cntF_le (hT : IsTree k P) (hk : 2 ≤ k) : 2 * cntF P (bstP k P R) k ≤ k := by
  classical
  set B := bstP k P R
  have hsplit := card_filter_add_card_filter_not (s := range k) (topF P B)
  simp only [card_range] at hsplit
  have hc : cntF P B k = ((range k).filter (topF P B)).card := rfl
  have hle : ((range k).filter (topF P B)).card ≤ ((range k).filter (fun x => ¬topF P B x)).card := by
    refine card_le_card_of_injOn (fun x => B x - 1) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨j, hj, hb, -, hnt⟩ := top_child (R := R) hT hk hx.1 hx.2
      simp only [B, hb, Nat.add_sub_cancel]
      exact ⟨hj, hnt⟩
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
      obtain ⟨j, -, hb, hPj, -⟩ := top_child (R := R) hT hk hx.1 hx.2
      obtain ⟨j', -, hb', hPj', -⟩ := top_child (R := R) hT hk hy.1 hy.2
      simp only [B, hb, hb', Nat.add_sub_cancel] at hxy
      rw [← hPj, ← hPj', hxy]
  omega

end Halving

/-! ### Connectivity of the new labels -/

section Joined

variable {k : ℕ} {P : ℕ → ℕ} (B : ℕ → ℕ)

/-- A selected edge: a non-top node and its parent. -/
def SE (k : ℕ) (P B : ℕ → ℕ) (a b : ℕ) : Prop := a < k ∧ ¬topF P B a ∧ b = P a

lemma se_bound (hT : IsTree k P) {a b : ℕ} (h : Relation.EqvGen (SE k P B) a b) :
    a = b ∨ (a < k ∧ b < k) := by
  induction h with
  | rel a b h =>
    obtain ⟨ha, -, rfl⟩ := h
    exact Or.inr ⟨ha, lt_of_le_of_lt (hT.le ha) ha⟩
  | refl => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2, h.1⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with rfl | h1 <;> rcases ih2 with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr ⟨h1.1, h2.2⟩

lemma to_top (hT : IsTree k P) {x : ℕ} (hx : x < k) :
    ∃ t < k, topF P B t ∧ labF P B x = cntF P B t ∧ Relation.EqvGen (SE k P B) x t := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases ht : topF P B x
    · exact ⟨x, hx, ht, labF_top ht, Relation.EqvGen.refl _⟩
    · have hne : P x ≠ x := fun h => ht (Or.inl h)
      have hlt : P x < x := lt_of_le_of_ne (hT.le hx) hne
      obtain ⟨t, htk, htt, hl, hj⟩ := ih (P x) hlt (by omega)
      refine ⟨t, htk, htt, by rw [labF_nontop ht hlt, hl], ?_⟩
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hx, ht, rfl⟩) hj

/-- **Same new label iff joined by selected edges.** -/
theorem labF_eq_iff (hT : IsTree k P) {x y : ℕ} (hx : x < k) (hy : y < k) :
    labF P B x = labF P B y ↔ Relation.EqvGen (SE k P B) x y := by
  constructor
  · intro h
    obtain ⟨t, -, ht, hl, hj⟩ := to_top B hT hx
    obtain ⟨t', -, ht', hl', hj'⟩ := to_top B hT hy
    have : t = t' := top_inj B ht ht' (by rw [← hl, ← hl', h])
    subst this
    exact Relation.EqvGen.trans _ _ _ hj (Relation.EqvGen.symm _ _ hj')
  · intro h
    clear hx hy
    induction h with
    | rel a b h =>
      obtain ⟨ha, hnt, rfl⟩ := h
      have hne : P a ≠ a := fun h => hnt (Or.inl h)
      exact labF_nontop hnt (lt_of_le_of_ne (hT.le ha) hne)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end Joined

end

end ExactMinCut.Model.Programs.LinPM

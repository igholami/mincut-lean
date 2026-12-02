import Mathlib
import ExactMinCut.Section09.SlotCoupling
import ExactMinCut.Section09.SlotTarget
import ExactMinCut.Section08.Lemma_8_4

/-!
# Removing the classical-choice blockers in the slot schedule

Two definitions in the slot model are made with classical choice, so a machine program cannot be
shown to reproduce them by computation:

* **(a) the batch times** `batchT` (`SlotCoupling.lean`), defined by iterating a `Classical.choose`
  of the next point of the batch-time set `Tset`;
* **(b) the slot edges** `slotEdge` (`SlotDrift.lean`), defined through `Fintype.equivFin`, which is
  `Trunc.out` of an existential and is not provably the identity even on `Fin m`.

## (a) Batch times are determined by their set

`batchT` is the **unique** strictly increasing enumeration of `Tset` (`batchT_range`,
`eq_batchT_of`): any strictly increasing `f : ℕ → ℝ` with `Set.range f = Tset` equals `batchT`.
So a machine sequence that is strictly increasing and hits exactly the batch-time set *is*
`batchT`, whatever choice function was used to define it.

For the grid used by the formal tower (every edge on the same grid `gridSet A D`), the grid points
have an explicit order-preserving index: `gIdx A D z = gridPt A D (-(z / D)) (D + 1 + z % D)` for
`z : ℤ` is strictly increasing (`gIdx_strictMono`) with range exactly `gridSet A D`
(`gIdx_range`). When no initial-tree time lies above `t₀`, the batch times are explicit:
`batchT 0 = t₀` and `batchT (j+1) = gIdx (z₀ + j)` for the first index `z₀` above `t₀`
(`batchT_shared_grid`). With tree times, `batchT` is the sorted merge, characterised by
`eq_batchT_of`.

## (b) Slot edges: any enumeration, by relabelling

For an arbitrary edge enumeration `e : E ≃ Fin |E|` (for instance the identity on `Fin m`, the
machine's order) define the slot model in `e`-order (`slotEdgeE`, `slotEventsE`, `evsOfE`,
`slotLawSE`). With the permutation `σ e = equivFin.trans e.symm`:

* the `e`-order slot law **is** the standard slot law of the relabelled schedule
  (`slotLawSE_eq`, `histE_eq`);
* the `e`-order event list is the image of the standard event list of the relabelled schedule
  (`evsOfE_eq`);
* the process commutes with relabelling: `relabelSt σ (runEvents G' K st l) =
  runEvents G K (relabelSt σ st) (l.map (evMap σ))` for the relabelled graph `G' = relabelG G σ`
  (`runEvents_relabel`); likewise Kruskal passes and the pass forests
  (`forest_relabel`);
* the relabelled graph has the same cuts: `cutCap_relabel`, `minCut_relabel`.

Hence every statement proved for the standard order (`equivFin`) about a graph `G'` transfers to
the `e`-order on `G = G'` relabelled back: the `e`-order process on `G` is, state for state and
forest for forest, the image under `σ` of the standard process on `relabelG G σ`, which has the same
minimum cut. Downstream theorems quantified over all graphs therefore cover the machine's order.

Not done here: restating each downstream guarantee (closures, coupling, main theorems) in `e`-order;
the transfer above is the tool, the restatements are not written.
-/

namespace ExactMinCut.Section09.CompSched

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

/-! ## (a) Batch times -/

section Batch

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {t₀ : ℝ}
variable {δ : ℝ} (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
include hΓ hδ ht₀

/-- The batch times enumerate exactly the batch-time set. -/
theorem batchT_range : Set.range (batchT Γ Tr τ t₀) = Tset Γ Tr τ t₀ := by
  ext q; constructor
  · rintro ⟨j, rfl⟩; exact batchT_mem hΓ hδ ht₀ j
  · intro hq; exact batchT_surj hΓ hδ ht₀ hq

/-- **Uniqueness.** Any strictly increasing enumeration of the batch-time set is `batchT`. -/
theorem eq_batchT_of {f : ℕ → ℝ} (hf : StrictMono f) (hr : Set.range f = Tset Γ Tr τ t₀) :
    f = batchT Γ Tr τ t₀ :=
  Set.range_injOn_strictMono_of_wellFoundedLT hf (batchT_strictMono hΓ hδ ht₀) (hr.trans (batchT_range hΓ hδ ht₀).symm)

end Batch

/-! ### Explicit index of a shared grid -/

section Grid

variable (A : ℝ) (D : ℕ)

/-- The `z`-th grid point in increasing order. -/
def gIdx (z : ℤ) : ℝ := gridPt A D (-(z / (D : ℤ))) (D + 1 + (z % (D : ℤ)).toNat)

variable {A D}

lemma emod_toNat_lt (hD : 1 ≤ D) (z : ℤ) : (z % (D : ℤ)).toNat < D := by
  have h1 : 0 ≤ z % (D : ℤ) := Int.emod_nonneg _ (by omega)
  have h2 : z % (D : ℤ) < D := Int.emod_lt_of_pos _ (by omega)
  omega

lemma gIdx_eq (hD : 1 ≤ D) (z : ℤ) :
    gIdx A D z = A * ((D + 1 + (z % (D : ℤ)).toNat : ℕ) : ℝ) * (2 : ℝ) ^ (z / (D : ℤ)) / (2 * D) := by
  unfold gIdx gridPt
  have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  rw [zpow_neg]
  field_simp

lemma gIdx_lt_succ (hA : 0 < A) (hD : 1 ≤ D) (z : ℤ) : gIdx A D z < gIdx A D (z + 1) := by
  rw [gIdx_eq hD, gIdx_eq hD]
  have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hDz : (0 : ℤ) < D := by exact_mod_cast (show 0 < D by omega)
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  have hq := Int.emod_add_ediv_mul z (D : ℤ)
  rw [mul_comm] at hq
  have h0 : 0 ≤ z % (D : ℤ) := Int.emod_nonneg _ (by omega)
  have hlt : z % (D : ℤ) < D := Int.emod_lt_of_pos _ hDz
  set q := z / (D : ℤ)
  set rr := z % (D : ℤ)
  have h2q : (0 : ℝ) < 2 ^ q := zpow_pos (by norm_num) q
  by_cases hc : rr + 1 < D
  · -- same band
    have e1 : (z + 1) / (D : ℤ) = q := by
      have : z + 1 = (rr + 1) + D * q := by omega
      rw [this, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) hc, zero_add]
    have e2 : (z + 1) % (D : ℤ) = rr + 1 := by
      have : z + 1 = (rr + 1) + D * q := by omega
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hc]
    rw [e1, e2]
    have : ((D + 1 + rr.toNat : ℕ) : ℝ) < ((D + 1 + (rr + 1).toNat : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    have := mul_lt_mul_of_pos_left this hA
    exact mul_lt_mul_of_pos_right this h2q
  · -- next band: `rr = D - 1`
    have hrr : rr = D - 1 := by omega
    have e1 : (z + 1) / (D : ℤ) = q + 1 := by
      have : z + 1 = 0 + D * (q + 1) := by rw [hrr] at hq; linarith
      rw [this, Int.add_mul_ediv_left _ _ (by omega)]; simp
    have e2 : (z + 1) % (D : ℤ) = 0 := by
      have : z + 1 = 0 + D * (q + 1) := by rw [hrr] at hq; linarith
      rw [this, Int.add_mul_emod_self_left]; simp
    rw [e1, e2, zpow_add₀ (by norm_num), zpow_one]
    have hk1 : ((D + 1 + rr.toNat : ℕ) : ℝ) = 2 * D := by
      rw [hrr]; push_cast
      have : ((D : ℤ) - 1).toNat = D - 1 := by omega
      rw [this, Nat.cast_sub hD]; ring
    have hk2 : ((D + 1 + (0 : ℤ).toNat : ℕ) : ℝ) = D + 1 := by simp
    rw [hk1, hk2]
    nlinarith [mul_pos hA h2q, mul_pos (mul_pos hA h2q) hD']

theorem gIdx_strictMono (hA : 0 < A) (hD : 1 ≤ D) : StrictMono (gIdx A D) :=
  strictMono_int_of_lt_succ (gIdx_lt_succ hA hD)

/-- The grid points are exactly the values of the index. -/
theorem gIdx_range (hD : 1 ≤ D) : Set.range (gIdx A D) = gridSet A D := by
  ext p; constructor
  · rintro ⟨z, rfl⟩
    refine ⟨-(z / (D : ℤ)), D + 1 + (z % (D : ℤ)).toNat, by omega, ?_, rfl⟩
    have := emod_toNat_lt hD z; omega
  · rintro ⟨r, k, hk1, hk2, rfl⟩
    refine ⟨(-r) * D + ((k : ℤ) - D - 1), ?_⟩
    have hDz : (0 : ℤ) < D := by exact_mod_cast (show 0 < D by omega)
    have h0 : 0 ≤ (k : ℤ) - D - 1 := by omega
    have h1 : (k : ℤ) - D - 1 < D := by omega
    have e1 : ((-r) * D + ((k : ℤ) - D - 1)) / (D : ℤ) = -r := by
      rw [show (-r) * (D : ℤ) + ((k : ℤ) - D - 1) = ((k : ℤ) - D - 1) + D * (-r) by ring,
        Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt h0 h1, zero_add]
    have e2 : ((-r) * D + ((k : ℤ) - D - 1)) % (D : ℤ) = (k : ℤ) - D - 1 := by
      rw [show (-r) * (D : ℤ) + ((k : ℤ) - D - 1) = ((k : ℤ) - D - 1) + D * (-r) by ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
    unfold gIdx
    rw [e1, e2, neg_neg]
    congr 2
    omega

end Grid

/-! ### Batch times of a shared grid without late trees -/

section SharedGrid

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
variable {A : ℝ} {D : ℕ} {Tr : Finset E} {τ : E → ℝ} {t₀ : ℝ}

/-- The explicit batch sequence of a shared grid: `t₀`, then the grid points from index `z₀` on. -/
def sharedT (A : ℝ) (D : ℕ) (t₀ : ℝ) (z₀ : ℤ) : ℕ → ℝ
  | 0 => t₀
  | j + 1 => gIdx A D (z₀ + j)

/-- **Explicit batch times.** On the shared grid, with no initial-tree time above `t₀`, and `z₀`
the first grid index above `t₀`, the batch times are `t₀` followed by the grid points from `z₀`. -/
theorem batchT_shared_grid (hA : 0 < A) (hD : 1 ≤ D) (ht₀ : 0 < t₀) {z₀ : ℤ}
    (hz₀ : t₀ < gIdx A D z₀) (hz₀' : gIdx A D (z₀ - 1) ≤ t₀) (hTr : ∀ f ∈ Tr, τ f ≤ t₀) :
    batchT (fun _ : E => gridSet A D) Tr τ t₀ = sharedT A D t₀ z₀ := by
  have hΓ : ∀ _ : E, IsGrid (1 / ((D : ℝ) + 1)) (gridSet A D) := fun _ => isGrid_gridSet hA hD
  have hδ : 1 / ((D : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hmono := gIdx_strictMono hA hD
  symm
  apply eq_batchT_of hΓ hδ ht₀
  · refine strictMono_nat_of_lt_succ fun j => ?_
    cases j with
    | zero => simpa [sharedT] using hz₀
    | succ j =>
      simp only [sharedT]
      exact hmono (by push_cast; omega)
  · ext x; constructor
    · rintro ⟨j, rfl⟩
      cases j with
      | zero => exact Or.inl rfl
      | succ j =>
        refine Or.inr ⟨?_, Or.inl ⟨Classical.arbitrary E, ?_⟩⟩
        · exact hz₀.trans_le (hmono.monotone (by omega))
        · rw [← gIdx_range hD]; exact ⟨_, rfl⟩
    · rintro (rfl | ⟨hx, ⟨a, ha⟩ | ⟨f, hf, rfl⟩⟩)
      · exact ⟨0, rfl⟩
      · rw [← gIdx_range hD] at ha
        obtain ⟨z, rfl⟩ := ha
        have hz : z₀ ≤ z := by
          by_contra h
          push Not at h
          have : gIdx A D z ≤ gIdx A D (z₀ - 1) := hmono.monotone (by omega)
          linarith
        refine ⟨(z - z₀).toNat + 1, ?_⟩
        simp only [sharedT]
        congr 1; omega
      · exact absurd (hTr f hf) (not_le.2 hx)

end SharedGrid

/-! ## (b) Relabelling edges -/

section Relabel

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The graph whose edge `a` is the edge `σ a` of `G`. -/
def relabelG (G : Multigraph V E) (σ : E ≃ E) : Multigraph V E :=
  ⟨fun a => G.ends (σ a), fun a => G.cap (σ a), fun a => G.cap_nonneg (σ a)⟩

/-- Relabel an event. -/
def evMap (σ : E ≃ E) : Event E → Event E
  | .tree e => .tree (σ e)
  | .occ e => .occ (σ e)

/-- Relabel a process state. -/
def relabelSt (σ : E ≃ E) (st : PState E) : PState E :=
  ⟨st.tree.image σ, fun i => (st.acc i).image σ⟩

variable (G : Multigraph V E) (σ : E ≃ E) (K : ℕ)

lemma joined_relabel (F : Finset E) (u v : V) :
    (relabelG G σ).Joined F u v ↔ G.Joined (F.image σ) u v := by
  unfold Multigraph.Joined
  have : (fun a b => ∃ e ∈ F, (relabelG G σ).ends e = (a, b) ∨ (relabelG G σ).ends e = (b, a)) =
      (fun a b => ∃ e ∈ F.image σ, G.ends e = (a, b) ∨ G.ends e = (b, a)) := by
    funext a b
    apply propext
    simp only [relabelG, mem_image]
    constructor
    · rintro ⟨e, he, h⟩; exact ⟨σ e, ⟨e, he, rfl⟩, h⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, h⟩; exact ⟨e, he, h⟩
  rw [this]

lemma relabelSt_empty : relabelSt σ (PState.empty : PState E) = PState.empty := by
  simp [relabelSt, PState.empty]

lemma joinedAt_relabel (st : PState E) (i : ℕ) (u v : V) :
    joinedAt (relabelG G σ) st i u v ↔ joinedAt G (relabelSt σ st) i u v := by
  unfold joinedAt
  rw [joined_relabel]
  simp [relabelSt, image_union]

lemma update_relabel (st : PState E) (j : ℕ) (e : E) :
    relabelSt σ { st with acc := Function.update st.acc j (insert e (st.acc j)) } =
      { relabelSt σ st with
        acc := Function.update (relabelSt σ st).acc j (insert (σ e) ((relabelSt σ st).acc j)) } := by
  simp only [relabelSt]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi; simp [image_insert]
  · simp [Function.update_of_ne hi]

/-- **The process commutes with relabelling, one step.** -/
theorem step_relabel (st : PState E) (ev : Event E) :
    relabelSt σ (step (relabelG G σ) K st ev) = step G K (relabelSt σ st) (evMap σ ev) := by
  cases ev with
  | tree e => simp [step, relabelSt, evMap, image_insert]
  | occ e =>
    simp only [step, evMap]
    have hP : ∀ i, (i < K ∧ ¬ joinedAt (relabelG G σ) st i ((relabelG G σ).ends e).1
        ((relabelG G σ).ends e).2) ↔
        (i < K ∧ ¬ joinedAt G (relabelSt σ st) i (G.ends (σ e)).1 (G.ends (σ e)).2) := by
      intro i; rw [joinedAt_relabel]; rfl
    split_ifs with h1 h2 h2
    · have hfind : Nat.find h1 = Nat.find h2 :=
        le_antisymm (Nat.find_mono fun i hi => (hP i).2 hi)
          (Nat.find_mono fun i hi => (hP i).1 hi)
      rw [hfind]
      exact update_relabel σ st _ e
    · exact absurd (let ⟨i, hi⟩ := h1; ⟨i, (hP i).1 hi⟩) h2
    · exact absurd (let ⟨i, hi⟩ := h2; ⟨i, (hP i).2 hi⟩) h1
    · rfl

/-- **The process commutes with relabelling.** -/
theorem runEvents_relabel (st : PState E) (l : List (Event E)) :
    relabelSt σ (runEvents (relabelG G σ) K st l) =
      runEvents G K (relabelSt σ st) (l.map (evMap σ)) := by
  induction l generalizing st with
  | nil => rfl
  | cons ev l ih =>
    simp only [runEvents, List.foldl_cons, List.map_cons] at ih ⊢
    rw [ih, step_relabel]

/-- One Kruskal step commutes with relabelling. -/
lemma kstep_relabel (s : Finset E × List (Event E)) (ev : Event E) :
    ((Section08.kstep (relabelG G σ) s ev).1.image σ,
        (Section08.kstep (relabelG G σ) s ev).2.map (evMap σ)) =
      Section08.kstep G (s.1.image σ, s.2.map (evMap σ)) (evMap σ ev) := by
  cases ev with
  | tree e =>
    by_cases hj : (relabelG G σ).Joined s.1 ((relabelG G σ).ends e).1 ((relabelG G σ).ends e).2
    · have hj' : G.Joined (s.1.image σ) (G.ends (σ e)).1 (G.ends (σ e)).2 :=
        (joined_relabel G σ s.1 _ _).1 hj
      simp only [Section08.kstep, evMap, hj, hj', ↓reduceIte, List.map_append, List.map_cons,
        List.map_nil]
    · have hj' : ¬ G.Joined (s.1.image σ) (G.ends (σ e)).1 (G.ends (σ e)).2 :=
        fun h => hj ((joined_relabel G σ s.1 _ _).2 h)
      simp only [Section08.kstep, evMap, hj, hj', ↓reduceIte, List.map_append, List.map_cons,
        List.map_nil, image_insert]
  | occ e =>
    by_cases hj : (relabelG G σ).Joined s.1 ((relabelG G σ).ends e).1 ((relabelG G σ).ends e).2
    · have hj' : G.Joined (s.1.image σ) (G.ends (σ e)).1 (G.ends (σ e)).2 :=
        (joined_relabel G σ s.1 _ _).1 hj
      simp only [Section08.kstep, evMap, hj, hj', ↓reduceIte, List.map_append, List.map_cons,
        List.map_nil]
    · have hj' : ¬ G.Joined (s.1.image σ) (G.ends (σ e)).1 (G.ends (σ e)).2 :=
        fun h => hj ((joined_relabel G σ s.1 _ _).2 h)
      simp only [Section08.kstep, evMap, hj, hj', ↓reduceIte, image_insert]

lemma foldl_kstep_relabel (s : Finset E × List (Event E)) (l : List (Event E)) :
    ((l.foldl (Section08.kstep (relabelG G σ)) s).1.image σ,
        (l.foldl (Section08.kstep (relabelG G σ)) s).2.map (evMap σ)) =
      (l.map (evMap σ)).foldl (Section08.kstep G) (s.1.image σ, s.2.map (evMap σ)) := by
  induction l generalizing s with
  | nil => rfl
  | cons ev l ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, kstep_relabel]

/-- A Kruskal pass commutes with relabelling. -/
theorem pass_relabel (l : List (Event E)) :
    (Section08.pass (relabelG G σ) l).1.image σ = (Section08.pass G (l.map (evMap σ))).1 ∧
      (Section08.pass (relabelG G σ) l).2.map (evMap σ) =
        (Section08.pass G (l.map (evMap σ))).2 := by
  have := foldl_kstep_relabel G σ (∅, []) l
  simp only [Section08.pass, image_empty, List.map_nil] at this ⊢
  rw [← this]; exact ⟨rfl, rfl⟩

theorem inp_relabel (i : ℕ) (l : List (Event E)) :
    (Section08.inp (relabelG G σ) i l).map (evMap σ) = Section08.inp G i (l.map (evMap σ)) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Section08.inp]; rw [(pass_relabel G σ _).2, ih]

/-- **Pass forests commute with relabelling.** -/
theorem forest_relabel (i : ℕ) (l : List (Event E)) :
    (Section08.forest (relabelG G σ) i l).image σ = Section08.forest G i (l.map (evMap σ)) := by
  simp only [Section08.forest]; rw [(pass_relabel G σ _).1, inp_relabel]

/-- Relabelling permutes the cut boundary. -/
lemma boundary_relabel (S : Finset V) :
    ((relabelG G σ).boundary S).image σ = G.boundary S := by
  ext x
  simp only [Multigraph.boundary, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro h
    refine ⟨σ.symm x, ?_, by simp⟩
    show G.Crosses S (σ (σ.symm x))
    simpa using h

/-- **Relabelling keeps cut capacities.** -/
theorem cutCap_relabel (S : Finset V) : (relabelG G σ).cutCap S = G.cutCap S := by
  unfold Multigraph.cutCap Multigraph.capOf
  rw [← boundary_relabel G σ S, sum_image (fun a _ b _ h => σ.injective h)]
  rfl

theorem minCut_relabel : (relabelG G σ).minCut = G.minCut := by
  unfold Multigraph.minCut
  split_ifs with h
  · congr 1; funext S; exact cutCap_relabel G σ S
  · rfl

end Relabel

/-! ### The slot model in an arbitrary edge order -/

section Order

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- The edge of slot `k` in the order `e`. -/
def slotEdgeE (e : E ≃ Fin (Fintype.card E)) (k : ℕ) : E :=
  e.symm ⟨k % Fintype.card E, Nat.mod_lt _ Fintype.card_pos⟩

/-- The relabelling turning the standard order into the order `e`. -/
def sigmaOf (e : E ≃ Fin (Fintype.card E)) : E ≃ E := (Fintype.equivFin E).trans e.symm

lemma sigma_slotEdge (e : E ≃ Fin (Fintype.card E)) (k : ℕ) :
    sigmaOf e (slotEdge k) = slotEdgeE e k := by
  simp [sigmaOf, slotEdge, slotEdgeE]

/-- The relabelled schedule: on edge `a` of the relabelled graph it carries the mean of `σ a`, and
its tree lists are pulled back by `σ`. -/
def relabelS (σ : E ≃ E) (S : Schedule E) : Schedule E :=
  ⟨S.t, fun b => (S.trees b).map σ.symm, fun b a => S.mean b (σ a)⟩

/-- Slot law in the order `e`. -/
def slotLawSE (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) : List ℕ → PMF ℕ := fun h =>
  poisPMF (S.mean (slotBatch (E := E) h.length) (slotEdgeE e h.length))

/-- **The `e`-order slot law is the standard slot law of the relabelled schedule.** -/
theorem slotLawSE_eq (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) :
    slotLawSE e S = slotLawS (relabelS (sigmaOf e) S) := by
  funext h
  simp [slotLawSE, slotLawS, relabelS, sigma_slotEdge]

theorem histE_eq (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (n : ℕ) :
    hist (slotLawSE e S) n = hist (slotLawS (relabelS (sigmaOf e) S)) n := by
  rw [slotLawSE_eq]

/-- Slot events in the order `e`. -/
def slotEventsE (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (k x : ℕ) : List (Event E) :=
  (if k % Fintype.card E = 0 then (S.trees (slotBatch (E := E) k)).map Event.tree else []) ++
    List.replicate x (.occ (slotEdgeE e k))

/-- The event list in the order `e`. -/
def evsOfE (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (h : List ℕ) : List (Event E) :=
  (h.foldl (fun (s : ℕ × List (Event E)) x => (s.1 + 1, s.2 ++ slotEventsE e S s.1 x))
    (0, [])).2

lemma slotEvents_map (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (k x : ℕ) :
    (slotEvents (relabelS (sigmaOf e) S) k x).map (evMap (sigmaOf e)) = slotEventsE e S k x := by
  simp only [slotEvents, slotEventsE, relabelS, List.map_append, List.map_replicate]
  congr 1
  · split_ifs
    · simp [List.map_map, Function.comp_def, evMap]
    · rfl
  · simp [evMap, sigma_slotEdge]

/-- **The `e`-order event list is the image of the standard event list of the relabelled
schedule.** -/
theorem evsOfE_eq (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (h : List ℕ) :
    (evsOf (relabelS (sigmaOf e) S) h).map (evMap (sigmaOf e)) = evsOfE e S h := by
  have key : ∀ (h : List ℕ) (n : ℕ) (l : List (Event E)),
      ((h.foldl (fun (s : ℕ × List (Event E)) x =>
          (s.1 + 1, s.2 ++ slotEvents (relabelS (sigmaOf e) S) s.1 x)) (n, l)).2).map
          (evMap (sigmaOf e)) =
        (h.foldl (fun (s : ℕ × List (Event E)) x => (s.1 + 1, s.2 ++ slotEventsE e S s.1 x))
          (n, l.map (evMap (sigmaOf e)))).2 := by
    intro h
    induction h with
    | nil => intro n l; rfl
    | cons x h ih =>
      intro n l
      simp only [List.foldl_cons]
      rw [ih, List.map_append, slotEvents_map]
  simpa [evsOf, evsOfE] using key h 0 []

/-- **The `e`-order process on `G` is the image of the standard process on the relabelled graph
with the relabelled schedule.** -/
theorem stateE_eq (G : Multigraph V E) (K : ℕ) (e : E ≃ Fin (Fintype.card E)) (S : Schedule E)
    (h : List ℕ) :
    relabelSt (sigmaOf e) (runEvents (relabelG G (sigmaOf e)) K PState.empty
        (evsOf (relabelS (sigmaOf e) S) h)) =
      runEvents G K PState.empty (evsOfE e S h) := by
  rw [runEvents_relabel, relabelSt_empty, evsOfE_eq]

/-- **The `e`-order pass forests are the images of the standard ones on the relabelled graph.** -/
theorem forestE_eq (G : Multigraph V E) (e : E ≃ Fin (Fintype.card E)) (S : Schedule E)
    (i : ℕ) (h : List ℕ) :
    (Section08.forest (relabelG G (sigmaOf e)) i (evsOf (relabelS (sigmaOf e) S) h)).image
        (sigmaOf e) = Section08.forest G i (evsOfE e S h) := by
  rw [forest_relabel, evsOfE_eq]

end Order

end

end ExactMinCut.Section09.CompSched

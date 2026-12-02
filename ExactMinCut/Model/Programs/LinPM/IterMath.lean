import Mathlib
import ExactMinCut.Model.Programs.LinPM.HierMach

/-!
# Iterating the Borůvka phase: congruence, number of phases, offsets

Paper reference: §4 (linear-time tree path minima via King's reduction). Supporting mathematics
for the machine iteration `LinPM/IterProg.lean`.

* **Congruence** (`bestP_congr`, `topF_congr`, `cntF_congr`, `labF_congr`, `tp_congr`): the
  phase's `best` array, tops, counts, labels and top numbering only depend on the parent and weight
  arrays **below `k`**. The machine keeps stale values above the current number of nodes, so this
  is what identifies the machine's arrays with `fo i`.
* **Phases** (`nph`): the first `i` with `k_i ≤ 1`; `k_i ≥ 2` before it, `k_nph = 1`, `nph ≤ n`
  (`nph_spec`, `nph_le`).
* **Offsets** (`off i = ∑_{j<i} k_j`, the position of phase `i`'s nodes in the Borůvka tree):
  **`tail_sum_le`** (`∑_{i ≤ j ≤ nph} k_j ≤ 2 k_i`, from halving), hence `off i + k_i ≤ 2n` for
  `i ≤ nph` (`off_add_le`) and `∑_{i<nph} k_i ≤ 2n` (`sum_k_le`).
-/

namespace ExactMinCut.Model.Programs.LinPM

open ExactMinCut.Model.Programs.Boruvka Finset

noncomputable section

/-! ### Congruence -/

section Congr

variable {k : ℕ} {P P' B B' : ℕ → ℕ} {R R' : ℕ → ℝ}

lemma upd_congr {b j : ℕ} (hb : b ≤ j) (hR : ∀ i ≤ j, R i = R' i) : upd R b j = upd R' b j := by
  unfold upd
  by_cases h0 : b = 0
  · simp [h0]
  · rw [hR (b - 1) (by omega), hR j le_rfl]

lemma bestP_congr (hP : ∀ j < k, P j = P' j) (hR : ∀ j < k, R j = R' j) (x : ℕ) :
    bestP (fun c => c) P R k x = bestP (fun c => c) P' R' k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun j hj => hP j (by omega)) (fun j hj => hR j (by omega))
    have hA : AtV (fun c => c) P k x ↔ AtV (fun c => c) P' k x := by
      unfold AtV; rw [hP k (by omega)]
    simp only [bestP]
    by_cases h : AtV (fun c => c) P k x
    · have h' := hA.1 h
      simp only [h, h', ↓reduceIte, ih']
      exact upd_congr (bestP_le (EU := fun c => c) (EV := P') (R := R') k x)
        (fun i hi => hR i (by omega))
    · have h' : ¬AtV (fun c => c) P' k x := fun h' => h (hA.2 h')
      simp only [h, h', ↓reduceIte, ih']

lemma topF_congr {x : ℕ} (hx : x < k) (hle : P x ≤ x) (hP : ∀ j < k, P j = P' j)
    (hB : ∀ j < k, B j = B' j) : topF P B x ↔ topF P' B' x := by
  unfold topF
  rw [← hP x hx, hB x hx, hB (P x) (by omega)]

lemma cntF_congr (hT : ∀ x < k, (topF P B x ↔ topF P' B' x)) {j : ℕ} (hj : j ≤ k) :
    cntF P B j = cntF P' B' j := by
  unfold cntF
  congr 1
  exact filter_congr fun x hx => hT x (by simp at hx; omega)

lemma labF_congr (hle : ∀ y < k, P y ≤ y) (hP : ∀ j < k, P j = P' j) (hB : ∀ j < k, B j = B' j) :
    ∀ x < k, labF P B x = labF P' B' x := by
  have hT : ∀ x < k, (topF P B x ↔ topF P' B' x) := fun x hx => topF_congr hx (hle x hx) hP hB
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases ht : topF P B x
    · rw [labF_top ht, labF_top ((hT x hx).1 ht), cntF_congr hT hx.le]
    · have ht' : ¬topF P' B' x := fun h => ht ((hT x hx).2 h)
      have hne : P x ≠ x := fun h => ht (Or.inl h)
      have hlt : P x < x := lt_of_le_of_ne (hle x hx) hne
      have hlt' : P' x < x := by rw [← hP x hx]; exact hlt
      rw [labF_nontop ht hlt, labF_nontop ht' hlt', ← hP x hx]
      exact ih _ hlt (by omega)

lemma tp_congr (hle : ∀ y < k, P y ≤ y) (hP : ∀ j < k, P j = P' j) (hB : ∀ j < k, B j = B' j)
    {c : ℕ} (hc : c < cntF P B k) : tp k P' B' c = tp k P B c := by
  have hT : ∀ x < k, (topF P B x ↔ topF P' B' x) := fun x hx => topF_congr hx (hle x hx) hP hB
  obtain ⟨h1, h2, h3⟩ := tp_spec (k := k) B hc
  have h2' := (hT _ h1).1 h2
  have h3' : cntF P' B' (tp k P B c) = c := by rw [← cntF_congr hT h1.le]; exact h3
  have := tp_of_top (k := k) (P := P') B' h1 h2'
  rw [h3'] at this
  exact this

end Congr

/-! ### Number of phases and offsets -/

section Phases

variable {n : ℕ} {P0 : ℕ → ℕ} {R0 : ℕ → ℝ}

lemma k_le (hT : IsTree n P0) : ∀ i, (fo n P0 R0 i).k ≤ n
  | 0 => le_rfl
  | i + 1 => (cntF_le _).trans (k_le hT i)

lemma k_pos (hT : IsTree n P0) (i : ℕ) : 0 < (fo n P0 R0 i).k :=
  (inv_all (R0 := R0) hT i).tree.pos

lemma k_half (hT : IsTree n P0) (i : ℕ) (h : 2 ≤ (fo n P0 R0 i).k) :
    2 * (fo n P0 R0 (i + 1)).k ≤ (fo n P0 R0 i).k :=
  two_mul_cntF_le (R := (fo n P0 R0 i).R) (inv_all (R0 := R0) hT i).tree h

lemma k_add_le (hT : IsTree n P0) :
    ∀ i, (∀ j < i, 2 ≤ (fo n P0 R0 j).k) → (fo n P0 R0 i).k + i ≤ n
  | 0, _ => by simp [fo]
  | i + 1, h => by
    have h1 := k_add_le hT i fun j hj => h j (by omega)
    have h3 := h i (by omega)
    have h2 := k_half (R0 := R0) hT i h3
    omega

lemma exists_small (hT : IsTree n P0) : ∃ i, (fo n P0 R0 i).k ≤ 1 := by
  by_contra hno
  push Not at hno
  have := k_add_le (R0 := R0) hT n fun j _ => hno j
  have := k_pos (R0 := R0) hT n
  omega

open Classical in
/-- The number of phases: the first `i` with `k_i ≤ 1`. -/
def nph (n : ℕ) (P0 : ℕ → ℕ) (R0 : ℕ → ℝ) : ℕ :=
  if h : ∃ i, (fo n P0 R0 i).k ≤ 1 then Nat.find h else 0

lemma nph_spec (hT : IsTree n P0) :
    (fo n P0 R0 (nph n P0 R0)).k = 1 ∧ ∀ i < nph n P0 R0, 2 ≤ (fo n P0 R0 i).k := by
  classical
  have h := exists_small (R0 := R0) hT
  have e : nph n P0 R0 = Nat.find h := by unfold nph; simp only [h, ↓reduceDIte]
  rw [e]
  refine ⟨?_, fun i hi => ?_⟩
  · have := Nat.find_spec h
    have := k_pos (R0 := R0) hT (Nat.find h)
    omega
  · have := Nat.find_min h hi
    omega

lemma nph_le (hT : IsTree n P0) : nph n P0 R0 ≤ n := by
  have h1 := (nph_spec (R0 := R0) hT).2
  have := k_add_le (R0 := R0) hT _ h1
  have := k_pos (R0 := R0) hT (nph n P0 R0)
  omega

/-- The offset of phase `i`'s nodes in the Borůvka tree. -/
def off (n : ℕ) (P0 : ℕ → ℕ) (R0 : ℕ → ℝ) (i : ℕ) : ℕ := ∑ j ∈ range i, (fo n P0 R0 j).k

lemma off_succ (i : ℕ) : off n P0 R0 (i + 1) = off n P0 R0 i + (fo n P0 R0 i).k := by
  simp [off, sum_range_succ]

/-- **Geometric tail.** -/
lemma tail_sum_le (hT : IsTree n P0) :
    ∀ r i, i + r = nph n P0 R0 →
      ∑ j ∈ Ico i (nph n P0 R0 + 1), (fo n P0 R0 j).k ≤ 2 * (fo n P0 R0 i).k
  | 0, i, h => by
    subst h
    rw [Nat.Ico_succ_singleton, sum_singleton]
    omega
  | r + 1, i, h => by
    have hlt : i < nph n P0 R0 + 1 := by omega
    rw [sum_eq_sum_Ico_succ_bot hlt]
    have ih := tail_sum_le hT r (i + 1) (by omega)
    have h2 := k_half (R0 := R0) hT i ((nph_spec (R0 := R0) hT).2 i (by omega))
    omega

lemma sum_le_two_n (hT : IsTree n P0) :
    ∑ j ∈ range (nph n P0 R0 + 1), (fo n P0 R0 j).k ≤ 2 * n := by
  have := tail_sum_le (R0 := R0) hT (nph n P0 R0) 0 (by omega)
  rw [range_eq_Ico]
  have h0 : (fo n P0 R0 0).k = n := rfl
  omega

lemma off_add_le (hT : IsTree n P0) {i : ℕ} (hi : i ≤ nph n P0 R0) :
    off n P0 R0 i + (fo n P0 R0 i).k ≤ 2 * n := by
  rw [← off_succ]
  refine le_trans ?_ (sum_le_two_n (R0 := R0) hT)
  exact sum_le_sum_of_subset (range_subset_range.2 (by omega))

lemma sum_k_le (hT : IsTree n P0) : ∑ j ∈ range (nph n P0 R0), (fo n P0 R0 j).k ≤ 2 * n := by
  refine le_trans ?_ (sum_le_two_n (R0 := R0) hT)
  exact sum_le_sum_of_subset (range_subset_range.2 (by omega))

end Phases

end

end ExactMinCut.Model.Programs.LinPM

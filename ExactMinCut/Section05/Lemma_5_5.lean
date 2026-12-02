import Mathlib
import ExactMinCut.Section05.NearestNoLarger

/-!
# Lemma 5.5 (the candidate pairs include the fixed optimum) — selection on a cycle

Paper reference: §5.3, candidate generation and Lemma 5.5 with its proof.

A cactus cycle of length `ℓ` carries the one-respecting capacities of its tree-edge identities in
cyclic order; we index positions by `ℤ` with an `ℓ`-periodic capacity `cap`. For each position the
algorithm selects, in each direction, the nearest *other* position of no larger capacity (at cyclic
distance `< ℓ`).

* `NearestFwd cap ℓ i d` / `NearestBack cap ℓ i d`: the selected position in the forward/backward
  direction is at distance `d`.
* `select_of_witness` (**the selection step of Lemma 5.5**): if the pair `i, i + d` (`1 ≤ d < ℓ`)
  has an arc all of whose interior capacities exceed both endpoint capacities — which is what
  Lemma 5.2 gives for the arc following the original connecting path — then, starting from the
  endpoint of larger capacity, the other endpoint is the selected one in that direction. Ties are
  covered: both directions apply.
* `cyclicBack` and `cyclicBack_spec`: the doubled-sequence stack scan (`NearestNoLarger.lean`) with
  the paper's discard rule computes exactly `NearestBack`; `cyclicFwd_spec` is the mirror image.

The remaining part of Lemma 5.5 — that the cactus cyclic order of an equivalence class agrees with
its order along an original path up to rotation and reversal — rests on the cactus representation.
-/

namespace ExactMinCut.Section05

/-- Forward selection: the nearest other position of no larger capacity is at distance `d`. -/
def NearestFwd (cap : ℤ → ℝ) (ℓ : ℕ) (i : ℤ) (d : ℕ) : Prop :=
  1 ≤ d ∧ d < ℓ ∧ cap (i + d) ≤ cap i ∧ ∀ k : ℕ, 1 ≤ k → k < d → cap i < cap (i + k)

/-- Backward selection. -/
def NearestBack (cap : ℤ → ℝ) (ℓ : ℕ) (i : ℤ) (d : ℕ) : Prop :=
  1 ≤ d ∧ d < ℓ ∧ cap (i - d) ≤ cap i ∧ ∀ k : ℕ, 1 ≤ k → k < d → cap i < cap (i - k)

lemma NearestFwd.unique {cap : ℤ → ℝ} {ℓ : ℕ} {i : ℤ} {d d' : ℕ} (h : NearestFwd cap ℓ i d)
    (h' : NearestFwd cap ℓ i d') : d = d' := by
  rcases lt_trichotomy d d' with hlt | heq | hgt
  · have := h'.2.2.2 d h.1 hlt; linarith [h.2.2.1]
  · exact heq
  · have := h.2.2.2 d' h'.1 hgt; linarith [h'.2.2.1]

lemma NearestBack.unique {cap : ℤ → ℝ} {ℓ : ℕ} {i : ℤ} {d d' : ℕ} (h : NearestBack cap ℓ i d)
    (h' : NearestBack cap ℓ i d') : d = d' := by
  rcases lt_trichotomy d d' with hlt | heq | hgt
  · have := h'.2.2.2 d h.1 hlt; linarith [h.2.2.1]
  · exact heq
  · have := h.2.2.2 d' h'.1 hgt; linarith [h'.2.2.1]

/-- **Selection step of Lemma 5.5.** A pair whose open arc has all interior capacities strictly
above both endpoints is selected from its larger-capacity endpoint. -/
theorem select_of_witness {cap : ℤ → ℝ} {ℓ : ℕ} {i : ℤ} {d : ℕ} (hd1 : 1 ≤ d) (hdℓ : d < ℓ)
    (hint : ∀ k : ℕ, 1 ≤ k → k < d → cap i < cap (i + k) ∧ cap (i + d) < cap (i + k)) :
    (cap (i + d) ≤ cap i → NearestFwd cap ℓ i d) ∧
      (cap i ≤ cap (i + d) → NearestBack cap ℓ (i + d) d) := by
  refine ⟨fun h => ⟨hd1, hdℓ, h, fun k hk hkd => (hint k hk hkd).1⟩, fun h => ?_⟩
  refine ⟨hd1, hdℓ, by simpa using h, fun k hk hkd => ?_⟩
  have := (hint (d - k) (by omega) (by omega)).2
  have hpos : i + d - k = i + ((d - k : ℕ) : ℤ) := by push_cast [Nat.cast_sub hkd.le]; ring
  rw [hpos]; exact this

/-! ### The doubled-sequence scan computes the selection -/

/-- Backward answer for position `i ∈ [0, ℓ)`: scan the doubled sequence, read the answer at the
second copy `ℓ + i`, and discard it if its distance reaches `ℓ`. -/
noncomputable def cyclicBack (cap : ℤ → ℝ) (ℓ i : ℕ) : Option ℕ :=
  match (scan (fun k => cap k) (2 * ℓ)).2.1 (ℓ + i) with
  | some s => if ℓ + i - s < ℓ then some (ℓ + i - s) else none
  | none => none

lemma periodic_sub {cap : ℤ → ℝ} {ℓ : ℕ} (hper : ∀ k : ℤ, cap (k + ℓ) = cap k) (k : ℤ) :
    cap (k - ℓ) = cap k := by
  have := hper (k - ℓ); simp at this; exact this.symm

/-- **The stack scan computes the backward selection.** -/
theorem cyclicBack_spec {cap : ℤ → ℝ} {ℓ : ℕ} (hper : ∀ k : ℤ, cap (k + ℓ) = cap k) {i : ℕ}
    (hi : i < ℓ) (d : ℕ) : cyclicBack cap ℓ i = some d ↔ NearestBack cap ℓ i d := by
  have htn : ℓ + i < 2 * ℓ := by omega
  have hcapt : cap ((ℓ + i : ℕ) : ℤ) = cap i := by push_cast; rw [add_comm]; exact hper i
  -- position `ℓ + i - k` of the doubled sequence carries `cap (i - k)`
  have hpos : ∀ k : ℕ, k ≤ ℓ + i → cap ((ℓ + i - k : ℕ) : ℤ) = cap ((i : ℤ) - k) := by
    intro k hk
    have : ((ℓ + i - k : ℕ) : ℤ) = ((i : ℤ) - k) + ℓ := by push_cast [Nat.cast_sub hk]; ring
    rw [this, hper]
  constructor
  · intro h
    unfold cyclicBack at h
    split at h
    · next s hs =>
      split_ifs at h with hlt
      · simp only [Option.some.injEq] at h
        have hp := (scan_answer_spec _ htn s).1 hs
        obtain ⟨hst, hle, hint⟩ := hp
        refine ⟨by omega, by omega, ?_, fun k hk hkd => ?_⟩
        · have := hpos d (by omega)
          have hs' : ℓ + i - d = s := by omega
          rw [hs'] at this
          simp only at hle
          rw [← this, ← hcapt]; exact hle
        · have := hint (ℓ + i - k) (by omega) (by omega)
          simp only at this
          rw [hpos k (by omega), hcapt] at this
          exact this
    · simp at h
  · intro h
    obtain ⟨hd1, hdℓ, hle, hint⟩ := h
    have hprev : IsPrevLE (fun k => cap k) (ℓ + i) (ℓ + i - d) := by
      refine ⟨by omega, ?_, fun r hr hrt => ?_⟩
      · show cap ((ℓ + i - d : ℕ) : ℤ) ≤ cap ((ℓ + i : ℕ) : ℤ)
        rw [hpos d (by omega), hcapt]; exact hle
      · show cap ((ℓ + i : ℕ) : ℤ) < cap (r : ℤ)
        have hr' : r = ℓ + i - (ℓ + i - r) := by omega
        rw [hr', hpos (ℓ + i - r) (by omega), hcapt]
        exact hint _ (by omega) (by omega)
    have hans := (scan_answer_spec _ htn _).2 hprev
    unfold cyclicBack
    rw [hans]
    simp only
    rw [ite_eq_left (by omega)]
    congr 1; omega

/-- Forward answer: the backward answer of the mirrored cycle. -/
noncomputable def cyclicFwd (cap : ℤ → ℝ) (ℓ i : ℕ) : Option ℕ :=
  cyclicBack (fun k => cap (-k)) ℓ ((ℓ - i) % ℓ)

/-- **The stack scan computes the forward selection** (mirror image). -/
theorem cyclicFwd_spec {cap : ℤ → ℝ} {ℓ : ℕ} (hper : ∀ k : ℤ, cap (k + ℓ) = cap k) {i : ℕ}
    (hi : i < ℓ) (d : ℕ) : cyclicFwd cap ℓ i = some d ↔ NearestFwd cap ℓ i d := by
  have hper' : ∀ k : ℤ, (fun k => cap (-k)) (k + ℓ) = (fun k => cap (-k)) k := by
    intro k; simp only
    have := periodic_sub hper (-k); rw [← this]; congr 1; ring
  have hℓ : 0 < ℓ := by omega
  unfold cyclicFwd
  rw [cyclicBack_spec hper' (Nat.mod_lt _ hℓ)]
  -- the mirrored position `(ℓ - i) % ℓ` is `-i` modulo `ℓ`
  have hmod : ∀ k : ℤ, cap (-(((ℓ - i) % ℓ : ℕ) : ℤ) + k) = cap (i + k) := by
    intro k
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp
    · have : (ℓ - i) % ℓ = ℓ - i := Nat.mod_eq_of_lt (by omega)
      rw [this]; push_cast [Nat.cast_sub hi.le]
      rw [← periodic_sub hper ((i : ℤ) + k)]; congr 1; ring
  unfold NearestBack NearestFwd
  simp only
  have e1 : ∀ k : ℕ, cap (-((((ℓ - i) % ℓ : ℕ) : ℤ) - k)) = cap (i + k) := by
    intro k; rw [← hmod k]; congr 1; ring
  have e0 : cap (-(((ℓ - i) % ℓ : ℕ) : ℤ)) = cap i := by
    have := hmod 0; simpa using this
  simp only [e1, e0]

end ExactMinCut.Section05

import Mathlib
import ExactMinCut.Model.Programs.BoruvkaStep
import ExactMinCut.Section10.DepthInterface

/-!
# The aggregation program (machine, verified)

Paper reference: §6.1 ("aggregate parallel edges into pairs"), §4 (computational model).

The aggregation step of the base case as a verified machine program. Its input is the edge
array of a recursion instance `H : Multigraph (Fin nv) (Fin M)`, which may have loops and
parallel edges: edge `x` has its ends at word addresses `IB + 2x`, `IB + 2x + 1` and its capacity
at real address `RB + x`.

* **Labels by rank.** `rk P j` is the number of `x < j` with `P x`, and `sl P a` is the `a`-th
  `x` with `P x`. The originals are the non-loop edges (`NL`), with original `a` the edge
  `sl NL a`. The pairs are the sorted endpoint pairs (`ky`), with pair ids in order of first
  occurrence: `IsF x` says `x` is the first non-loop edge with its pair, and
  `pid x = rk IsF (fk (ky x))`. A program can compute these labels exactly, which is not the
  case for `Fintype.equivFin`.
* **`aggProg`.** It clears an `nv × nv` table at `TB`. It then makes one pass over the edges
  (`body`): read the ends and skip loops; sort the ends (`sortS`); look up the table entry at
  `TB + s·nv + t`. If the entry is `0`, it starts a new pair (`newP`): it writes the pair ends at
  `ZE + 2k`, `ZE + 2k + 1`, sets the table entry to `k + 1` and clears the sum at real `k`. In
  every case it then records the original (`recS`): pair id at `PR + a`, capacity at `CAP + a`,
  and the capacity added to the pair's sum at real address `id`.
* **Memory after `j` edges** (`memF`, `rmemF`), and the update lemmas `memF_new`, `memF_old`,
  `memF_skip`, `rmemF_new`, `rmemF_old`, `rmemF_skip`.
* **Run theorems.** `body_T` covers one edge (cost `≤ 200`), `pass_T` the pass, `clr_T` the
  clearing. **`aggProg_triple`** is the whole program, at cost `≤ aggCost nv M =
  14 nv² + 204 M + 40`. **`aggProg_run`** says the run is deterministic and the same on every
  bit stream.

-/

namespace ExactMinCut.AggProgram

open Finset Classical ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs

noncomputable section

/-! ### Prefix ranks -/

section Rank

variable (P : ℕ → Prop)

/-- The number of `x < j` with `P x`. -/
def rk (j : ℕ) : ℕ := ((range j).filter P).card

lemma rk_zero : rk P 0 = 0 := by simp [rk]

lemma rk_succ (j : ℕ) : rk P (j + 1) = rk P j + if P j then 1 else 0 := by
  unfold rk
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma rk_succ_of {j : ℕ} (h : P j) : rk P (j + 1) = rk P j + 1 := by
  rw [rk_succ, ite_eq_left h]

lemma rk_succ_of_not {j : ℕ} (h : ¬ P j) : rk P (j + 1) = rk P j := by
  rw [rk_succ, ite_eq_right h, add_zero]

lemma rk_mono {i j : ℕ} (h : i ≤ j) : rk P i ≤ rk P j :=
  card_le_card fun x hx => by
    simp only [mem_filter, mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩

lemma rk_le (j : ℕ) : rk P j ≤ j := (card_filter_le _ _).trans (by simp)

lemma rk_lt {x y : ℕ} (hx : P x) (hxy : x < y) : rk P x < rk P y := by
  have h1 := rk_succ_of P hx
  have h2 := rk_mono P (show x + 1 ≤ y by omega)
  omega

lemma rk_inj {x y : ℕ} (hx : P x) (hy : P y) (h : rk P x = rk P y) : x = y := by
  rcases lt_trichotomy x y with hl | rfl | hl
  · exact absurd h (rk_lt P hx hl).ne
  · rfl
  · exact absurd h (rk_lt P hy hl).ne'

lemma rk_exists {N a : ℕ} (ha : a < rk P N) : ∃ x < N, P x ∧ rk P x = a := by
  induction N with
  | zero => simp [rk_zero] at ha
  | succ N ih =>
    by_cases h : a < rk P N
    · obtain ⟨x, hx, h1, h2⟩ := ih h; exact ⟨x, by omega, h1, h2⟩
    · rw [rk_succ] at ha
      split_ifs at ha with hP
      · exact ⟨N, by omega, hP, by omega⟩
      · omega

/-- The `a`-th element (from `0`) satisfying `P`. -/
def sl (a : ℕ) : ℕ := if h : ∃ x, P x ∧ rk P x = a then Nat.find h else 0

lemma sl_spec {a : ℕ} (h : ∃ x, P x ∧ rk P x = a) : P (sl P a) ∧ rk P (sl P a) = a := by
  unfold sl; rw [dite_eq_left h]; exact Nat.find_spec h

lemma sl_rk {x : ℕ} (hx : P x) : sl P (rk P x) = x := by
  have h : ∃ y, P y ∧ rk P y = rk P x := ⟨x, hx, rfl⟩
  have := sl_spec P h
  exact rk_inj P this.1 hx this.2

lemma sl_lt {N a : ℕ} (ha : a < rk P N) : sl P a < N ∧ P (sl P a) ∧ rk P (sl P a) = a := by
  obtain ⟨x, hx, h1, h2⟩ := rk_exists P ha
  subst h2; rw [sl_rk P h1]; exact ⟨hx, h1, rfl⟩

lemma rk_le_of {N : ℕ} (hP : ∀ x, P x → x < N) (j : ℕ) : rk P j ≤ N := by
  unfold rk
  calc ((range j).filter P).card ≤ (range N).card :=
        card_le_card fun x hx => by
          simp only [mem_filter] at hx; exact mem_range.2 (hP x hx.2)
    _ = N := card_range N

end Rank

/-! ### The canonical (rank-labelled) aggregation data -/

section Data

variable {nv M : ℕ} (H : Multigraph (Fin nv) (Fin M))

/-- First end of edge `x` (as a word), `0` past the end. -/
def eu (x : ℕ) : ℕ := if h : x < M then ((H.ends ⟨x, h⟩).1 : ℕ) else 0
/-- Second end of edge `x`. -/
def ev (x : ℕ) : ℕ := if h : x < M then ((H.ends ⟨x, h⟩).2 : ℕ) else 0
/-- Capacity of edge `x`. -/
def capx (x : ℕ) : ℝ := if h : x < M then H.cap ⟨x, h⟩ else 0
/-- Edge `x` exists and is not a loop. -/
def NL (x : ℕ) : Prop := x < M ∧ eu H x ≠ ev H x
/-- The sorted endpoint pair of edge `x`. -/
def ky (x : ℕ) : ℕ × ℕ := (min (eu H x) (ev H x), max (eu H x) (ev H x))
/-- Edge `x` is the first non-loop edge with its endpoint pair. -/
def IsF (x : ℕ) : Prop := NL H x ∧ ∀ y < x, NL H y → ky H y ≠ ky H x
/-- The first non-loop edge with endpoint pair `k`. -/
def fk (k : ℕ × ℕ) : ℕ := if h : ∃ y, NL H y ∧ ky H y = k then Nat.find h else 0
/-- The pair id of a non-loop edge: the rank of its pair's first edge among first edges. -/
def pid (x : ℕ) : ℕ := rk (IsF H) (fk H (ky H x))
/-- The pair table after `j` edges: `id + 1` for the pairs seen, `0` otherwise. -/
def tabv (j : ℕ) (k : ℕ × ℕ) : ℕ :=
  if ∃ y < j, NL H y ∧ ky H y = k then rk (IsF H) (fk H k) + 1 else 0
/-- The capacity accumulated in pair `k` after `j` edges. -/
def psum (j k : ℕ) : ℝ := ∑ x ∈ range j, if NL H x ∧ pid H x = k then capx H x else 0

lemma eu_lt {x : ℕ} (hx : x < M) : eu H x < nv := by
  simp only [eu, dite_eq_left hx]; exact Fin.isLt _

lemma ev_lt {x : ℕ} (hx : x < M) : ev H x < nv := by
  simp only [ev, dite_eq_left hx]; exact Fin.isLt _

lemma ky_lt {x : ℕ} (hx : NL H x) : (ky H x).1 < (ky H x).2 ∧ (ky H x).2 < nv := by
  have h1 := eu_lt H hx.1; have h2 := ev_lt H hx.1; have h3 := hx.2
  simp only [ky]; omega

lemma fk_spec {x : ℕ} (hx : NL H x) :
    NL H (fk H (ky H x)) ∧ ky H (fk H (ky H x)) = ky H x ∧ fk H (ky H x) ≤ x ∧
      IsF H (fk H (ky H x)) := by
  have h : ∃ y, NL H y ∧ ky H y = ky H x := ⟨x, hx, rfl⟩
  simp only [fk, dite_eq_left h]
  obtain ⟨h1, h2⟩ := Nat.find_spec h
  refine ⟨h1, h2, Nat.find_min' h ⟨hx, rfl⟩, h1, fun y hy hyN hk => ?_⟩
  exact Nat.find_min h hy ⟨hyN, hk.trans h2⟩

lemma fk_of_IsF {x : ℕ} (hx : IsF H x) : fk H (ky H x) = x := by
  obtain ⟨-, h2, h3, -⟩ := fk_spec H hx.1
  rcases Nat.lt_or_ge (fk H (ky H x)) x with hl | hl
  · exact absurd h2 (hx.2 _ hl (fk_spec H hx.1).1)
  · omega

lemma pid_of_IsF {x : ℕ} (hx : IsF H x) : pid H x = rk (IsF H) x := by
  unfold pid; rw [fk_of_IsF H hx]

lemma not_IsF {x : ℕ} (hx : NL H x) (hf : ¬ IsF H x) : ∃ y < x, NL H y ∧ ky H y = ky H x := by
  by_contra hc
  push Not at hc
  exact hf ⟨hx, fun y hy hyN => hc y hy hyN⟩

lemma pid_lt {y j : ℕ} (hy : NL H y) (hyj : y < j) : pid H y < rk (IsF H) j := by
  obtain ⟨-, -, h3, h4⟩ := fk_spec H hy
  exact rk_lt _ h4 (by omega)

lemma pid_lt_succ {y : ℕ} (hy : NL H y) : pid H y < rk (IsF H) (y + 1) := pid_lt H hy (by omega)

lemma tabv_zero (k : ℕ × ℕ) : tabv H 0 k = 0 := by simp [tabv]

lemma tabv_succ (j : ℕ) (k : ℕ × ℕ) :
    tabv H (j + 1) k = if NL H j ∧ ky H j = k then rk (IsF H) (fk H k) + 1 else tabv H j k := by
  unfold tabv
  by_cases hj : NL H j ∧ ky H j = k
  · rw [ite_eq_left hj, ite_eq_left ⟨j, by omega, hj⟩]
  · rw [ite_eq_right hj]
    congr 1
    apply propext
    constructor
    · rintro ⟨y, hy, h⟩
      rcases Nat.lt_or_ge y j with hl | hl
      · exact ⟨y, hl, h⟩
      · have : y = j := by omega
        subst this; exact absurd h hj
    · rintro ⟨y, hy, h⟩; exact ⟨y, by omega, h⟩

lemma tabv_new {j : ℕ} (hj : IsF H j) : tabv H j (ky H j) = 0 := by
  unfold tabv
  rw [ite_eq_right]
  rintro ⟨y, hy, hyN, hk⟩
  exact hj.2 y hy hyN hk

lemma tabv_old {j : ℕ} (hj : NL H j) (hf : ¬ IsF H j) : tabv H j (ky H j) = pid H j + 1 := by
  unfold tabv pid
  rw [ite_eq_left (not_IsF H hj hf)]

lemma psum_zero (k : ℕ) : psum H 0 k = 0 := by simp [psum]

lemma psum_succ (j k : ℕ) :
    psum H (j + 1) k = psum H j k + if NL H j ∧ pid H j = k then capx H j else 0 := by
  unfold psum; rw [sum_range_succ]

lemma psum_new (j : ℕ) : psum H j (rk (IsF H) j) = 0 := by
  unfold psum
  refine sum_eq_zero fun y hy => ?_
  rw [mem_range] at hy
  rw [ite_eq_right]
  rintro ⟨hyN, he⟩
  exact absurd he (pid_lt H hyN hy).ne

/-- The machine's word memory after `j` edges: the table at `TB`, the pair ends at `ZE`, the pair
ids of the originals at `PR`, everything else as in `M0`. -/
def memF (TB ZE PR : ℕ) (M0 : ℕ → ℕ) (j a : ℕ) : ℕ :=
  if TB ≤ a ∧ a < TB + nv * nv then tabv H j ((a - TB) / nv, (a - TB) % nv)
  else if ZE ≤ a ∧ a < ZE + 2 * rk (IsF H) j then
    (if (a - ZE) % 2 = 0 then (ky H (sl (IsF H) ((a - ZE) / 2))).1
      else (ky H (sl (IsF H) ((a - ZE) / 2))).2)
  else if PR ≤ a ∧ a < PR + rk (NL H) j then pid H (sl (NL H) (a - PR))
  else M0 a

/-- The machine's real memory after `j` edges: pair sums at `0, 1, …`, original capacities at
`CAP`, everything else as in `R0`. -/
def rmemF (CAP : ℕ) (R0 : ℕ → ℝ) (j a : ℕ) : ℝ :=
  if a < rk (IsF H) j then psum H j a
  else if CAP ≤ a ∧ a < CAP + rk (NL H) j then capx H (sl (NL H) (a - CAP))
  else R0 a

lemma divmod_key {s t nv : ℕ} (ht : t < nv) : (s * nv + t) / nv = s ∧ (s * nv + t) % nv = t := by
  have hnv : 0 < nv := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnv, Nat.div_eq_of_lt ht, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

lemma key_lt {s t nv : ℕ} (hs : s < nv) (ht : t < nv) : s * nv + t < nv * nv := by nlinarith

lemma eq_of_divmod {i s t nv : ℕ} (h1 : i / nv = s) (h2 : i % nv = t) : i = s * nv + t := by
  have := Nat.div_add_mod' i nv; rw [h1, h2] at this; omega

lemma NL_lt {x : ℕ} (hx : NL H x) : x < M := hx.1
lemma IsF_lt {x : ℕ} (hx : IsF H x) : x < M := hx.1.1

lemma rkF_le (j : ℕ) : rk (IsF H) j ≤ M := rk_le_of _ (fun _ hx => IsF_lt H hx) j
lemma rkN_le (j : ℕ) : rk (NL H) j ≤ M := rk_le_of _ (fun _ hx => NL_lt H hx) j

lemma tabv_skip {j : ℕ} (hj : ¬ NL H j) : tabv H (j + 1) = tabv H j := by
  funext k; rw [tabv_succ, ite_eq_right (fun h => hj h.1)]

lemma tabv_keep {j : ℕ} (hj : NL H j) (hf : ¬ IsF H j) : tabv H (j + 1) = tabv H j := by
  funext k; rw [tabv_succ]
  split_ifs with h
  · obtain ⟨-, rfl⟩ := h
    rw [tabv_old H hj hf]; rfl
  · rfl

lemma tabv_ne {j : ℕ} {k : ℕ × ℕ} (hk : k ≠ ky H j) : tabv H (j + 1) k = tabv H j k := by
  rw [tabv_succ, ite_eq_right (fun h => hk h.2.symm)]

section Mem

variable {TB ZE PR CAP : ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ}

/-- The word-memory layout: table, pair ends and pair-id regions are disjoint. -/
structure WReg (nv M TB ZE PR : ℕ) : Prop where
  tz : TB + nv * nv ≤ ZE ∨ ZE + 2 * M ≤ TB
  tp : TB + nv * nv ≤ PR ∨ PR + M ≤ TB
  zp : ZE + 2 * M ≤ PR ∨ PR + M ≤ ZE

lemma memF_skip {j : ℕ} (hj : ¬ NL H j) :
    memF H TB ZE PR M0 (j + 1) = memF H TB ZE PR M0 j := by
  have hf : ¬ IsF H j := fun h => hj h.1
  funext a
  unfold memF
  rw [tabv_skip H hj, rk_succ_of_not _ hj, rk_succ_of_not _ hf]

lemma memF_new (hW : WReg nv M TB ZE PR) {j : ℕ} (hj : IsF H j) :
    memF H TB ZE PR M0 (j + 1) =
      Function.update (Function.update (Function.update (Function.update (memF H TB ZE PR M0 j)
        (TB + ((ky H j).1 * nv + (ky H j).2)) (rk (IsF H) j + 1))
        (ZE + (rk (IsF H) j + rk (IsF H) j)) (ky H j).1)
        (ZE + (rk (IsF H) j + rk (IsF H) j) + 1) (ky H j).2)
        (PR + rk (NL H) j) (rk (IsF H) j) := by
  obtain ⟨hst, htn⟩ := ky_lt H hj.1
  have hjM := IsF_lt H hj
  have hmp : rk (IsF H) j ≤ j := rk_le _ j
  have hoa : rk (NL H) j ≤ j := rk_le _ j
  have hkey := key_lt (show (ky H j).1 < nv by omega) htn
  obtain ⟨hd1, hd2⟩ := divmod_key (s := (ky H j).1) htn
  have hF1 := rk_succ_of _ hj
  have hN1 := rk_succ_of _ hj.1
  have hslF : sl (IsF H) (rk (IsF H) j) = j := sl_rk _ hj
  have hslN : sl (NL H) (rk (NL H) j) = j := sl_rk _ hj.1
  have hpid : pid H j = rk (IsF H) j := pid_of_IsF H hj
  have htz := hW.tz; have htp := hW.tp; have hzp := hW.zp
  set mp := rk (IsF H) j with hmpd
  set oa := rk (NL H) j with hoad
  set s := (ky H j).1
  set t := (ky H j).2
  funext a
  simp only [Function.update_apply]
  by_cases hP : a = PR + oa
  · rw [ite_eq_left hP]
    subst hP
    unfold memF
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      hslN, hpid]
  rw [ite_eq_right hP]
  by_cases hZ2 : a = ZE + (mp + mp) + 1
  · rw [ite_eq_left hZ2]
    subst hZ2
    unfold memF
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show ZE + (mp + mp) + 1 - ZE = 2 * mp + 1 by omega, ite_eq_right (by omega),
      show (2 * mp + 1) / 2 = mp by omega, hslF]
  rw [ite_eq_right hZ2]
  by_cases hZ1 : a = ZE + (mp + mp)
  · rw [ite_eq_left hZ1]
    subst hZ1
    unfold memF
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show ZE + (mp + mp) - ZE = 2 * mp by omega, ite_eq_left (by omega),
      show 2 * mp / 2 = mp by omega, hslF]
  rw [ite_eq_right hZ1]
  by_cases hT : a = TB + (s * nv + t)
  · rw [ite_eq_left hT]
    subst hT
    unfold memF
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, hd1, hd2, tabv_succ,
      ite_eq_left ⟨hj.1, rfl⟩, fk_of_IsF H hj]
  rw [ite_eq_right hT]
  unfold memF
  rw [hF1, hN1]
  by_cases hTr : TB ≤ a ∧ a < TB + nv * nv
  · rw [ite_eq_left hTr, ite_eq_left hTr]
    refine tabv_ne H fun hk => hT ?_
    have h1 : (a - TB) / nv = s := congrArg Prod.fst hk
    have h2 : (a - TB) % nv = t := congrArg Prod.snd hk
    have := eq_of_divmod h1 h2
    omega
  rw [ite_eq_right hTr, ite_eq_right hTr]
  by_cases hZr : ZE ≤ a ∧ a < ZE + 2 * mp
  · rw [ite_eq_left (by omega), ite_eq_left hZr]
  rw [ite_eq_right (by omega), ite_eq_right hZr]
  by_cases hPr : PR ≤ a ∧ a < PR + oa
  · rw [ite_eq_left (by omega), ite_eq_left hPr]
  rw [ite_eq_right (by omega), ite_eq_right hPr]

lemma memF_old (hW : WReg nv M TB ZE PR) {j : ℕ} (hj : NL H j) (hf : ¬ IsF H j) :
    memF H TB ZE PR M0 (j + 1) =
      Function.update (memF H TB ZE PR M0 j) (PR + rk (NL H) j) (pid H j) := by
  have hjM := NL_lt H hj
  have hoa : rk (NL H) j ≤ j := rk_le _ j
  have hmp : rk (IsF H) j ≤ j := rk_le _ j
  have hN1 := rk_succ_of _ hj
  have hF1 := rk_succ_of_not _ hf
  have hslN : sl (NL H) (rk (NL H) j) = j := sl_rk _ hj
  have htz := hW.tz; have htp := hW.tp; have hzp := hW.zp
  set oa := rk (NL H) j
  funext a
  simp only [Function.update_apply]
  unfold memF
  rw [tabv_keep H hj hf, hN1, hF1]
  by_cases hP : a = PR + oa
  · rw [ite_eq_left hP]
    subst hP
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, hslN]
  rw [ite_eq_right hP]
  by_cases hTr : TB ≤ a ∧ a < TB + nv * nv
  · rw [ite_eq_left hTr, ite_eq_left hTr]
  rw [ite_eq_right hTr, ite_eq_right hTr]
  by_cases hZr : ZE ≤ a ∧ a < ZE + 2 * rk (IsF H) j
  · rw [ite_eq_left hZr, ite_eq_left hZr]
  rw [ite_eq_right hZr, ite_eq_right hZr]
  by_cases hPr : PR ≤ a ∧ a < PR + oa
  · rw [ite_eq_left (by omega), ite_eq_left hPr]
  rw [ite_eq_right (by omega), ite_eq_right hPr]

lemma rmemF_skip {j : ℕ} (hj : ¬ NL H j) : rmemF H CAP R0 (j + 1) = rmemF H CAP R0 j := by
  have hf : ¬ IsF H j := fun h => hj h.1
  funext a
  unfold rmemF
  have hp : ∀ k, psum H (j + 1) k = psum H j k := fun k => by
    rw [psum_succ, ite_eq_right (fun h => hj h.1), add_zero]
  rw [rk_succ_of_not _ hj, rk_succ_of_not _ hf, hp]

lemma rmemF_new (hCAP : M ≤ CAP) {j : ℕ} (hj : IsF H j) :
    rmemF H CAP R0 (j + 1) = Function.update (Function.update (rmemF H CAP R0 j)
      (CAP + rk (NL H) j) (capx H j)) (rk (IsF H) j) (capx H j) := by
  have hjM := IsF_lt H hj
  have hmp : rk (IsF H) j ≤ j := rk_le _ j
  have hF1 := rk_succ_of _ hj
  have hN1 := rk_succ_of _ hj.1
  have hslN : sl (NL H) (rk (NL H) j) = j := sl_rk _ hj.1
  have hpid : pid H j = rk (IsF H) j := pid_of_IsF H hj
  set mp := rk (IsF H) j
  set oa := rk (NL H) j
  funext a
  simp only [Function.update_apply]
  unfold rmemF
  rw [hF1, hN1, psum_succ]
  by_cases hm : a = mp
  · subst hm
    rw [ite_eq_left rfl, ite_eq_left (by omega), psum_new, ite_eq_left ⟨hj.1, hpid⟩, zero_add]
  rw [ite_eq_right hm]
  by_cases hc : a = CAP + oa
  · subst hc
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      hslN]
  rw [ite_eq_right hc]
  by_cases hlt : a < mp
  · rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right (by omega), add_zero]
  rw [ite_eq_right (by omega), ite_eq_right hlt]
  by_cases hCr : CAP ≤ a ∧ a < CAP + oa
  · rw [ite_eq_left (by omega), ite_eq_left hCr]
  rw [ite_eq_right (by omega), ite_eq_right hCr]

lemma rmemF_old (hCAP : M ≤ CAP) {j : ℕ} (hj : NL H j) (hf : ¬ IsF H j) :
    rmemF H CAP R0 (j + 1) = Function.update (Function.update (rmemF H CAP R0 j)
      (CAP + rk (NL H) j) (capx H j)) (pid H j) (psum H j (pid H j) + capx H j) := by
  have hjM := NL_lt H hj
  have hF1 := rk_succ_of_not _ hf
  have hN1 := rk_succ_of _ hj
  have hslN : sl (NL H) (rk (NL H) j) = j := sl_rk _ hj
  obtain ⟨-, -, hfk, hfF⟩ := fk_spec H hj
  have hplt : pid H j < rk (IsF H) j := by
    have : fk H (ky H j) < j := by
      rcases Nat.lt_or_ge (fk H (ky H j)) j with h | h
      · exact h
      · exfalso; have : fk H (ky H j) = j := by omega
        exact hf (this ▸ hfF)
    exact rk_lt _ hfF this
  have hmpM := rkF_le H j
  set oa := rk (NL H) j
  funext a
  simp only [Function.update_apply]
  unfold rmemF
  rw [hF1, hN1, psum_succ]
  by_cases hm : a = pid H j
  · subst hm
    rw [ite_eq_left rfl, ite_eq_left hplt, ite_eq_left ⟨hj, rfl⟩]
  rw [ite_eq_right hm]
  by_cases hc : a = CAP + oa
  · subst hc
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      hslN]
  rw [ite_eq_right hc]
  by_cases hlt : a < rk (IsF H) j
  · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_right (fun h => hm h.2.symm), add_zero]
  rw [ite_eq_right hlt, ite_eq_right hlt]
  by_cases hCr : CAP ≤ a ∧ a < CAP + oa
  · rw [ite_eq_left (by omega), ite_eq_left hCr]
  rw [ite_eq_right (by omega), ite_eq_right hCr]

end Mem

end Data

/-! ### The program -/

section Prog

/-- The addresses of the aggregation program. -/
structure AP where
  /-- Input edge ends (word memory): edge `x` at `IB + 2x`, `IB + 2x + 1`. -/
  IB : ℕ
  /-- Input capacities (real memory): edge `x` at `RB + x`. -/
  RB : ℕ
  /-- The `nv × nv` pair table (word memory). -/
  TB : ℕ
  /-- Output pair ends (word memory): pair `k` at `ZE + 2k`, `ZE + 2k + 1`. -/
  ZE : ℕ
  /-- Output pair id of each original (word memory). -/
  PR : ℕ
  /-- Output original capacities (real memory). -/
  CAP : ℕ

/-- `x + x` (register `70 = x`). -/
def eX2 : Expr := .bin .add (.reg 70) (.reg 70)
/-- First end of edge `x`. -/
def eU (A : AP) : Expr := .load (.bin .add (.const A.IB) eX2)
/-- Second end of edge `x`. -/
def eV (A : AP) : Expr := .load (.bin .add (.bin .add (.const A.IB) eX2) (.const 1))

/-- Sort the ends: `73 := min`, `74 := max`. -/
def sortS : Stmt :=
  .seq (.assign 73 (.reg 71)) (.seq (.assign 74 (.reg 72))
    (.cond (.bin .lt (.reg 72) (.reg 71)) (.seq (.assign 73 (.reg 72)) (.assign 74 (.reg 71))) .nop))

/-- The table address of the sorted pair. -/
def eKey (A : AP) (nv : ℕ) : Expr :=
  .bin .add (.const A.TB) (.bin .add (.bin .mul (.reg 73) (.const nv)) (.reg 74))

/-- `ZE + 2 mp`. -/
def eZ1 (A : AP) : Expr := .bin .add (.const A.ZE) (.bin .add (.reg 78) (.reg 78))
/-- `ZE + 2 mp + 1`. -/
def eZ2 (A : AP) : Expr := .bin .add (eZ1 A) (.const 1)

/-- A new pair: id `mp`, table entry `mp + 1`, ends written, sum cleared, `mp := mp + 1`. -/
def newP (A : AP) : Stmt :=
  .seq (.assign 76 (.bin .add (.reg 78) (.const 1))) (.seq (.store (.reg 75) (.reg 76))
    (.seq (.store (eZ1 A) (.reg 73)) (.seq (.store (eZ2 A) (.reg 74))
      (.seq (.rstore (.reg 78) .zero) (.assign 78 (.bin .add (.reg 78) (.const 1)))))))

/-- The capacity of edge `x`. -/
def eRB (A : AP) : RExpr := .load (.bin .add (.const A.RB) (.reg 70))

/-- Record original `oa`: its pair id, its capacity, add it to the pair's sum, `oa := oa + 1`. -/
def recS (A : AP) : Stmt :=
  .seq (.assign 76 (.bin .sub (.reg 76) (.const 1)))
    (.seq (.store (.bin .add (.const A.PR) (.reg 77)) (.reg 76))
      (.seq (.rstore (.bin .add (.const A.CAP) (.reg 77)) (eRB A))
        (.seq (.rstore (.reg 76) (.add (.load (.reg 76)) (eRB A)))
          (.assign 77 (.bin .add (.reg 77) (.const 1))))))

/-- A non-loop edge. -/
def work (A : AP) (nv : ℕ) : Stmt :=
  .seq (.seq sortS (.seq (.assign 75 (eKey A nv)) (.assign 76 (.load (.reg 75)))))
    (.seq (.cond (.bin .eq (.reg 76) (.const 0)) (newP A) .nop) (recS A))

/-- One edge `x`: skip loops, process non-loop edges, `x := x + 1`. -/
def body (A : AP) (nv : ℕ) : Stmt :=
  .seq (.assign 71 (eU A)) (.seq (.assign 72 (eV A))
    (.seq (.cond (.bin .eq (.reg 71) (.reg 72)) .nop (work A nv))
      (.assign 70 (.bin .add (.reg 70) (.const 1)))))

/-- Clear one table entry. -/
def clrBody (A : AP) : Stmt :=
  .seq (.store (.bin .add (.const A.TB) (.reg 68)) (.const 0))
    (.assign 68 (.bin .add (.reg 68) (.const 1)))

/-- **The aggregation program.** Clear the `nv × nv` table, then one pass over the `M` input
edges: non-loop compaction, bucketing by sorted endpoint pair (first-occurrence pair ids), the
pair ends at `ZE`, the pair id of every original at `PR`, the original capacities at `CAP`, and
the pair capacities summed at real `0, 1, …`. -/
def aggProg (A : AP) (nv M : ℕ) : Stmt :=
  .seq (.assign 68 (.const 0)) (.seq (.assign 67 (.const (nv * nv)))
    (.seq (.loop (.bin .lt (.reg 68) (.reg 67)) (clrBody A))
      (.seq (.assign 70 (.const 0)) (.seq (.assign 69 (.const M))
        (.seq (.assign 77 (.const 0)) (.seq (.assign 78 (.const 0))
          (.loop (.bin .lt (.reg 70) (.reg 69)) (body A nv))))))))

lemma aggProg_noFlip (A : AP) (nv M : ℕ) : Section06.ScaleChain.NoFlip (aggProg A nv M) := by
  simp [Section06.ScaleChain.NoFlip, aggProg, clrBody, body, work, recS, newP, sortS]

/-- The layout of the aggregation program. -/
structure ALay (w nv M : ℕ) (A : AP) : Prop where
  hw : 1 < 2 ^ w
  wreg : WReg nv M A.TB A.ZE A.PR
  ib_t : A.IB + 2 * M ≤ A.TB ∨ A.TB + nv * nv ≤ A.IB
  ib_z : A.IB + 2 * M ≤ A.ZE ∨ A.ZE + 2 * M ≤ A.IB
  ib_p : A.IB + 2 * M ≤ A.PR ∨ A.PR + M ≤ A.IB
  cap : M ≤ A.CAP
  rb : M ≤ A.RB
  rb_cap : A.CAP + M ≤ A.RB ∨ A.RB + M ≤ A.CAP
  w_ib : A.IB + 2 * M < 2 ^ w
  w_tb : A.TB + nv * nv < 2 ^ w
  w_ze : A.ZE + 2 * M < 2 ^ w
  w_pr : A.PR + M < 2 ^ w
  w_cap : A.CAP + M < 2 ^ w
  w_rb : A.RB + M < 2 ^ w
  w_nv : nv < 2 ^ w

end Prog

/-! ### Segment triples -/

section Seg

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

open CCLin (T_assign T_store T_seq T_condT T_condF T_nop T_fin)

theorem T_rstore {st : State} {a : Expr} {e : RExpr} {x : ℕ} {v : ℝ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.rstore a e)
      (fun o st' => o = .normal ∧
        st' = { st with rmem := Function.update st.rmem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_rstore a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

/-- The effect of a segment on registers, memories and stream position. -/
def Eff (st : State) (R : ℕ → ℕ) (Mm : ℕ → ℕ) (Rm : ℕ → ℝ) (x : State) : Prop :=
  x.regs = R ∧ x.mem = Mm ∧ x.rmem = Rm ∧ x.pos = st.pos

theorem sortS_T (hw1 : 1 < 2 ^ w) {st : State} {u v : ℕ} (h71 : st.regs 71 = u)
    (h72 : st.regs 72 = v) :
    Triple w p ω (· = st) sortS (fun o x => o = .normal ∧
      Eff st (Function.update (Function.update st.regs 73 (min u v)) 74 (max u v)) st.mem st.rmem x)
      20 := by
  have h1 := T_assign (w := w) (p := p) (ω := ω) (st := st) (r := 73) (e := .reg 71) (v := u)
    (by simp [Expr.eval, h71])
  set st1 : State := { st with regs := Function.update st.regs 73 u }
  have h2 := T_assign (w := w) (p := p) (ω := ω) (st := st1) (r := 74) (e := .reg 72) (v := v)
    (by simp [st1, Expr.eval, h72])
  set st2 : State := { st1 with regs := Function.update st1.regs 74 v }
  have hc : Triple w p ω (· = st2)
      (.cond (.bin .lt (.reg 72) (.reg 71)) (.seq (.assign 73 (.reg 72)) (.assign 74 (.reg 71))) .nop)
      (fun o x => o = .normal ∧
        Eff st (Function.update (Function.update st.regs 73 (min u v)) 74 (max u v)) st.mem st.rmem x)
      10 := by
    by_cases hvu : v < u
    · refine triple_cost_mono (T_condT (v := 1) (by simp [st2, st1, Expr.eval, BinOp.eval, h71, h72,
        hvu, hw1]) one_ne_zero (T_fin (T_seq (T_assign (v := v) (by simp [st2, st1, Expr.eval, h72]))
          (T_assign (v := u) (by simp [st2, st1, Expr.eval, h71]))) ?_)) (by simp [Expr.size])
      refine ⟨rfl, ?_, rfl, rfl, rfl⟩
      funext r
      simp only [st2, st1, Function.update_apply]
      rw [min_eq_right hvu.le, max_eq_left hvu.le]
      split_ifs <;> rfl
    · refine triple_cost_mono (T_condF (by simp [st2, st1, Expr.eval, BinOp.eval, h71, h72,
        hvu]) (T_fin T_nop ?_)) (by simp [Expr.size])
      refine ⟨rfl, ?_, rfl, rfl, rfl⟩
      push Not at hvu
      funext r
      simp only [st2, st1, Function.update_apply]
      rw [min_eq_left hvu, max_eq_right hvu]
  unfold sortS
  exact triple_cost_mono (T_seq h1 (T_seq h2 hc)) (by simp [Expr.size])

theorem pre_T (hw1 : 1 < 2 ^ w) {A : AP} {nv : ℕ} {st : State} {u v : ℕ} (h71 : st.regs 71 = u)
    (h72 : st.regs 72 = v) (hnv : nv < 2 ^ w) (hu : u < nv) (hv : v < nv)
    (hTB : A.TB + nv * nv < 2 ^ w) :
    Triple w p ω (· = st) (.seq sortS (.seq (.assign 75 (eKey A nv)) (.assign 76 (.load (.reg 75)))))
      (fun o x => o = .normal ∧ Eff st (Function.update (Function.update (Function.update
        (Function.update st.regs 73 (min u v)) 74 (max u v)) 75 (A.TB + (min u v * nv + max u v)))
        76 (st.mem (A.TB + (min u v * nv + max u v)))) st.mem st.rmem x) 40 := by
  have hk := key_lt (show min u v < nv by omega) (show max u v < nv by omega)
  have b1 : min u v * nv < 2 ^ w := by omega
  have b2 : min u v * nv + max u v < 2 ^ w := by omega
  have b3 : A.TB + (min u v * nv + max u v) < 2 ^ w := by omega
  have b4 : A.TB < 2 ^ w := by omega
  refine triple_cost_mono (triple_seq (B₂ := 12) (sortS_T hw1 h71 h72) (Boruvka.lift fun x hx => ?_))
    (by norm_num)
  obtain ⟨hr, hm, hrm, hp⟩ := hx
  refine triple_cost_mono (T_seq (T_assign (v := A.TB + (min u v * nv + max u v))
    (by simp [eKey, Expr.eval, BinOp.eval, hr, b1, b2, b3, b4, hnv]))
    (T_fin (T_assign (v := st.mem (A.TB + (min u v * nv + max u v))) (by simp [Expr.eval, hm]))
      ⟨rfl, ?_, hm, hrm, hp⟩)) (by simp [eKey, Expr.size])
  simp [hr]

theorem newP_T {A : AP} {st : State} {ia mp s t : ℕ} (hw1 : 1 < 2 ^ w) (h75 : st.regs 75 = ia)
    (h78 : st.regs 78 = mp) (h73 : st.regs 73 = s) (h74 : st.regs 74 = t)
    (hZ : A.ZE + (mp + mp) + 1 < 2 ^ w) :
    Triple w p ω (· = st) (newP A) (fun o x => o = .normal ∧
      Eff st (Function.update (Function.update st.regs 76 (mp + 1)) 78 (mp + 1))
        (Function.update (Function.update (Function.update st.mem ia (mp + 1))
          (A.ZE + (mp + mp)) s) (A.ZE + (mp + mp) + 1) t)
        (Function.update st.rmem mp 0) x) 40 := by
  have b0 : mp + 1 < 2 ^ w := by omega
  have b1 : mp + mp < 2 ^ w := by omega
  have b2 : A.ZE + (mp + mp) < 2 ^ w := by omega
  have b3 : A.ZE < 2 ^ w := by omega
  unfold newP
  refine triple_cost_mono (T_seq (T_assign (v := mp + 1) (by simp [Expr.eval, BinOp.eval, h78, b0, hw1]))
    (T_seq (T_store (x := ia) (v := mp + 1) (by simp [Expr.eval, h75]) (by simp [Expr.eval]))
    (T_seq (T_store (x := A.ZE + (mp + mp)) (v := s) (by simp [eZ1, Expr.eval, BinOp.eval, h78, b1, b2, b3])
      (by simp [Expr.eval, h73]))
    (T_seq (T_store (x := A.ZE + (mp + mp) + 1) (v := t)
      (by simp [eZ2, eZ1, Expr.eval, BinOp.eval, h78, b1, b2, b3, hZ, hw1]) (by simp [Expr.eval, h74]))
    (T_seq (T_rstore (x := mp) (v := 0) (by simp [Expr.eval, h78]) (by simp [RExpr.eval]))
      (T_fin (T_assign (v := mp + 1) (by simp [Expr.eval, BinOp.eval, h78, b0, hw1]))
        ⟨rfl, rfl, rfl, rfl, rfl⟩)))))) (by simp [eZ2, eZ1, Expr.size, RExpr.size])

theorem recS_T {A : AP} {st : State} {d oa j : ℕ} (hw1 : 1 < 2 ^ w) (h76 : st.regs 76 = d)
    (h77 : st.regs 77 = oa) (h70 : st.regs 70 = j) (hd : d < 2 ^ w)
    (hPR : A.PR + oa < 2 ^ w) (hCAP : A.CAP + oa < 2 ^ w) (hRB : A.RB + j < 2 ^ w)
    (hoa : oa + 1 < 2 ^ w) :
    Triple w p ω (· = st) (recS A) (fun o x => o = .normal ∧
      Eff st (Function.update (Function.update st.regs 76 (d - 1)) 77 (oa + 1))
        (Function.update st.mem (A.PR + oa) (d - 1))
        (Function.update (Function.update st.rmem (A.CAP + oa) (st.rmem (A.RB + j))) (d - 1)
          (Function.update st.rmem (A.CAP + oa) (st.rmem (A.RB + j)) (d - 1) +
            Function.update st.rmem (A.CAP + oa) (st.rmem (A.RB + j)) (A.RB + j))) x) 50 := by
  have b0 : d - 1 < 2 ^ w := by omega
  have b1 : A.PR < 2 ^ w := by omega
  have b2 : A.CAP < 2 ^ w := by omega
  have b3 : A.RB < 2 ^ w := by omega
  unfold recS
  refine triple_cost_mono (T_seq (T_assign (v := d - 1) (by simp [Expr.eval, BinOp.eval, h76, b0, hw1]))
    (T_seq (T_store (x := A.PR + oa) (v := d - 1) (by simp [Expr.eval, BinOp.eval, h77, b1, hPR])
      (by simp [Expr.eval]))
    (T_seq (T_rstore (x := A.CAP + oa) (v := st.rmem (A.RB + j))
      (by simp [Expr.eval, BinOp.eval, h77, b2, hCAP]) (by simp [eRB, RExpr.eval, Expr.eval, BinOp.eval, h70, b3, hRB]))
    (T_seq (T_rstore (x := d - 1)
      (v := Function.update st.rmem (A.CAP + oa) (st.rmem (A.RB + j)) (d - 1) +
            Function.update st.rmem (A.CAP + oa) (st.rmem (A.RB + j)) (A.RB + j))
      (by simp [Expr.eval]) (by simp [eRB, RExpr.eval, Expr.eval, BinOp.eval, h70, b3, hRB]))
      (T_fin (T_assign (v := oa + 1) (by simp [Expr.eval, BinOp.eval, h77, hoa, hw1]))
        ⟨rfl, rfl, rfl, rfl, rfl⟩))))) (by simp [eRB, Expr.size, RExpr.size])

end Seg

/-! ### The main pass -/

section Main

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {nv M : ℕ} (H : Multigraph (Fin nv) (Fin M)) (A : AP) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (P0 : ℕ)

open CCLin (T_assign T_store T_seq T_condT T_condF T_nop T_fin)

/-- The pass invariant after `j` edges, without the edge counter. -/
def AIr (j : ℕ) (st : State) : Prop :=
  st.regs 69 = M ∧ st.regs 77 = rk (NL H) j ∧ st.regs 78 = rk (IsF H) j ∧
    st.mem = memF H A.TB A.ZE A.PR M0 j ∧ st.rmem = rmemF H A.CAP R0 j ∧ st.pos = P0

/-- The pass invariant after `j` edges. -/
def AI (j : ℕ) (st : State) : Prop := st.regs 70 = j ∧ AIr H A M0 R0 P0 j st

variable {H A M0 R0 P0}

lemma memF_out {TB ZE PR a : ℕ} (j : ℕ) (hT : ¬ (TB ≤ a ∧ a < TB + nv * nv))
    (hZ : ¬ (ZE ≤ a ∧ a < ZE + 2 * M)) (hP : ¬ (PR ≤ a ∧ a < PR + M)) :
    memF H TB ZE PR M0 j a = M0 a := by
  have h1 := rkF_le H j; have h2 := rkN_le H j
  unfold memF
  rw [ite_eq_right hT, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma memF_tab {TB ZE PR : ℕ} (j : ℕ) {s t : ℕ} (hs : s < nv) (ht : t < nv) :
    memF H TB ZE PR M0 j (TB + (s * nv + t)) = tabv H j (s, t) := by
  have hk := key_lt hs ht
  obtain ⟨h1, h2⟩ := divmod_key (s := s) ht
  unfold memF
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, h1, h2]

lemma rmemF_out {CAP a : ℕ} (j : ℕ) (ha : M ≤ a) (hC : ¬ (CAP ≤ a ∧ a < CAP + M)) :
    rmemF H CAP R0 j a = R0 a := by
  have h1 := rkF_le H j; have h2 := rkN_le H j
  unfold rmemF
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma rmemF_lt {CAP a : ℕ} (j : ℕ) (ha : a < rk (IsF H) j) :
    rmemF H CAP R0 j a = psum H j a := by
  unfold rmemF; rw [ite_eq_left ha]

/-- The conditional and the record of a non-loop edge. -/
theorem work_T (hL : ALay w nv M A)
    (hrin : ∀ x < M, R0 (A.RB + x) = capx H x)
    {j : ℕ} (hj : NL H j) {st : State} (h70 : st.regs 70 = j) (h71 : st.regs 71 = eu H j)
    (h72 : st.regs 72 = ev H j) (hI : AIr H A M0 R0 P0 j st) :
    Triple w p ω (· = st) (work A nv)
      (fun o x => o = .normal ∧ x.regs 70 = j ∧ AIr H A M0 R0 P0 (j + 1) x) 160 := by
  obtain ⟨h69, h77, h78, hm, hrm, hp⟩ := hI
  have hw1 := hL.hw
  have hjM := NL_lt H hj
  have hu := eu_lt H hjM; have hv := ev_lt H hjM
  have hMw : M < 2 ^ w := by have := hL.w_ib; omega
  have hoa : rk (NL H) j ≤ j := rk_le _ j
  have hmp : rk (IsF H) j ≤ j := rk_le _ j
  have hcapM := hL.cap; have hrbM := hL.rb; have hrc := hL.rb_cap
  have hcj : R0 (A.RB + j) = capx H j := hrin j hjM
  have hRBj : rmemF H A.CAP R0 j (A.RB + j) = capx H j := by
    rw [rmemF_out j (by omega) (by omega)]; exact hcj
  set s := min (eu H j) (ev H j)
  set t := max (eu H j) (ev H j)
  have hky : ky H j = (s, t) := rfl
  set oa := rk (NL H) j
  set mp := rk (IsF H) j
  unfold work
  refine triple_cost_mono (triple_seq (B₂ := 110)
    (pre_T hw1 h71 h72 hL.w_nv hu hv hL.w_tb) (Boruvka.lift fun x hx => ?_)) (by norm_num)
  obtain ⟨hxr, hxm, hxrm, hxp⟩ := hx
  have hx76 : x.regs 76 = tabv H j (s, t) := by
    rw [hxr, hm]; simp only [Function.update_self]
    exact memF_tab j (by omega) (by omega)
  have hx70 : x.regs 70 = j := by rw [hxr]; simp [h70]
  have hx77 : x.regs 77 = oa := by rw [hxr]; simp [h77]
  have hx78 : x.regs 78 = mp := by rw [hxr]; simp [h78]
  have hx75 : x.regs 75 = A.TB + (s * nv + t) := by rw [hxr]; simp; rfl
  have hx73 : x.regs 73 = s := by rw [hxr]; simp; rfl
  have hx74 : x.regs 74 = t := by rw [hxr]; simp; rfl
  have hx69 : x.regs 69 = M := by rw [hxr]; simp [h69]
  by_cases hF : IsF H j
  · -- a new pair
    have ht0 : tabv H j (s, t) = 0 := by rw [← hky]; exact tabv_new H hF
    have hmpM : mp < M := by omega
    refine triple_cost_mono (triple_seq (B₂ := 50)
      (T_condT (v := 1) (by simp [Expr.eval, BinOp.eval, hx76, ht0, hw1]) one_ne_zero
        (newP_T hw1 hx75 hx78 hx73 hx74 (by have := hL.w_ze; omega)))
      (Boruvka.lift fun y hy => ?_)) (by simp [Expr.size])
    obtain ⟨hyr, hym, hyrm, hyp⟩ := hy
    have hy76 : y.regs 76 = mp + 1 := by rw [hyr]; simp
    have hy77 : y.regs 77 = oa := by rw [hyr]; simp [hx77]
    have hy70 : y.regs 70 = j := by rw [hyr]; simp [hx70]
    refine triple_conseq (recS_T hw1 hy76 hy77 hy70 (by omega) (by have := hL.w_pr; omega)
      (by have := hL.w_cap; omega) (by have := hL.w_rb; omega) (by omega)) (fun _ h => h) ?_ le_rfl
    rintro o z ⟨ho, hzr, hzm, hzrm, hzp⟩
    refine ⟨ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hzr]; simp [hy70]
    · rw [hzr, hyr]; simp [hx69]
    · rw [hzr]; simp [rk_succ_of _ hj, oa]
    · rw [hzr, hyr]; simp [rk_succ_of _ hF, mp]
    · rw [hzm, hym, hxm, hm, memF_new H hL.wreg hF, Nat.add_sub_cancel]; rfl
    · rw [hzrm, hyrm, hxrm, hrm, rmemF_new H hcapM hF, Nat.add_sub_cancel]
      have e1 : A.RB + j ≠ A.CAP + oa := by omega
      have e2 : A.RB + j ≠ mp := by omega
      have e3 : A.CAP + oa ≠ mp := by omega
      funext a
      simp only [Function.update_apply, e1, e2, e3.symm, ite_false, hRBj]
      split_ifs <;> simp_all
    · rw [hzp, hyp, hxp, hp]
  · -- an old pair
    obtain ⟨-, -, hfk, hfF⟩ := fk_spec H hj
    have ht1 : tabv H j (s, t) = pid H j + 1 := by rw [← hky]; exact tabv_old H hj hF
    have hplt : pid H j < mp := by
      have : fk H (ky H j) < j := by
        rcases Nat.lt_or_ge (fk H (ky H j)) j with h | h
        · exact h
        · exfalso; have : fk H (ky H j) = j := by omega
          exact hF (this ▸ hfF)
      exact rk_lt _ hfF this
    refine triple_cost_mono (triple_seq (B₂ := 50)
      (T_condF (by simp [Expr.eval, BinOp.eval, hx76, ht1]) T_nop)
      (Boruvka.lift fun y hy => ?_)) (by simp [Expr.size])
    obtain ⟨rfl, rfl⟩ := hy
    have hx76' : x.regs 76 = pid H j + 1 := hx76.trans ht1
    refine triple_conseq (recS_T hw1 hx76' hx77 hx70 (by omega) (by have := hL.w_pr; omega)
      (by have := hL.w_cap; omega) (by have := hL.w_rb; omega) (by omega)) (fun _ h => h) ?_ le_rfl
    rintro o z ⟨ho, hzr, hzm, hzrm, hzp⟩
    refine ⟨ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hzr]; simp [hx70]
    · rw [hzr]; simp [hx69]
    · rw [hzr]; simp [rk_succ_of _ hj, oa]
    · rw [hzr]; simp [rk_succ_of_not _ hF, hx78, mp]
    · rw [hzm, hxm, hm, memF_old H hL.wreg hj hF, Nat.add_sub_cancel]
    · rw [hzrm, hxrm, hrm, rmemF_old H hcapM hj hF, Nat.add_sub_cancel]
      have e1 : A.RB + j ≠ A.CAP + oa := by omega
      have e4 : pid H j ≠ A.CAP + oa := by omega
      simp only [Function.update_apply, e1, e4, ite_false, hRBj, rmemF_lt j hplt]
      rfl
    · rw [hzp, hxp, hp]

/-- **One edge.** -/
theorem body_T (hL : ALay w nv M A)
    (hin : ∀ x < M, M0 (A.IB + (x + x)) = eu H x ∧ M0 (A.IB + (x + x) + 1) = ev H x)
    (hrin : ∀ x < M, R0 (A.RB + x) = capx H x) {j : ℕ} (hjM : j < M) :
    Triple w p ω (AI H A M0 R0 P0 j) (body A nv)
      (fun o st => o = .normal ∧ AI H A M0 R0 P0 (j + 1) st) 200 := by
  refine Boruvka.lift fun st ⟨h70, hI⟩ => ?_
  obtain ⟨h69, h77, h78, hm, hrm, hp⟩ := hI
  have hw1 := hL.hw
  have hib := hL.w_ib
  have ht := hL.ib_t; have hz := hL.ib_z; have hpr := hL.ib_p
  have b1 : j + j < 2 ^ w := by omega
  have b2 : A.IB + (j + j) < 2 ^ w := by omega
  have b3 : A.IB + (j + j) + 1 < 2 ^ w := by omega
  have b4 : A.IB < 2 ^ w := by omega
  have b5 : j + 1 < 2 ^ w := by omega
  have hU : st.mem (A.IB + (j + j)) = eu H j := by
    rw [hm, memF_out j (by omega) (by omega) (by omega)]; exact (hin j hjM).1
  have hV : st.mem (A.IB + (j + j) + 1) = ev H j := by
    rw [hm, memF_out j (by omega) (by omega) (by omega)]; exact (hin j hjM).2
  set R2 := Function.update (Function.update st.regs 71 (eu H j)) 72 (ev H j) with hR2
  set st2 : State := { st with regs := R2 } with hst2
  have hc : Triple w p ω (· = st2) (.cond (.bin .eq (.reg 71) (.reg 72)) .nop (work A nv))
      (fun o x => o = .normal ∧ x.regs 70 = j ∧ AIr H A M0 R0 P0 (j + 1) x) 170 := by
    by_cases hNL : NL H j
    · refine triple_cost_mono (T_condF (by simp [st2, hR2, Expr.eval, BinOp.eval, hNL.2])
        (work_T hL hrin hNL (by simp [st2, hR2, h70]) (by simp [st2, hR2]) (by simp [st2, hR2])
          ⟨by simp [st2, hR2, h69], by simp [st2, hR2, h77], by simp [st2, hR2, h78], hm, hrm, hp⟩))
        (by simp [Expr.size])
    · have heq : eu H j = ev H j := by
        by_contra hne; exact hNL ⟨hjM, hne⟩
      have hF : ¬ IsF H j := fun h => hNL h.1
      refine triple_cost_mono (T_condT (v := 1) (by simp [st2, hR2, Expr.eval, BinOp.eval, heq, hw1])
        one_ne_zero (T_fin T_nop ⟨rfl, by simp [st2, hR2, h70], by simp [st2, hR2, h69], ?_, ?_, ?_, ?_, hp⟩))
        (by simp [Expr.size])
      · simp [st2, hR2, h77, rk_succ_of_not _ hNL]
      · simp [st2, hR2, h78, rk_succ_of_not _ hF]
      · rw [memF_skip H hNL]; exact hm
      · rw [rmemF_skip H hNL]; exact hrm
  unfold body
  refine triple_cost_mono (T_seq (T_assign (v := eu H j)
    (by simp [eU, eX2, Expr.eval, BinOp.eval, h70, b1, b2, b4, hU]))
    (T_seq (T_assign (v := ev H j) (by simp [eV, eX2, Expr.eval, BinOp.eval, h70, b1, b2, b3, b4,
      hw1, hV])) (triple_seq (B₂ := 4) hc (Boruvka.lift fun x hx => ?_)))) ?_
  · obtain ⟨hx70, hx69, hx77, hx78, hxm, hxrm, hxp⟩ := hx
    exact T_fin (T_assign (v := j + 1) (by simp [Expr.eval, BinOp.eval, hx70, b5, hw1]))
      ⟨rfl, by simp, by simp [hx69], by simp [hx77], by simp [hx78], hxm, hxrm, hxp⟩
  · simp [eU, eV, eX2, Expr.size]

/-- **The main pass.** -/
theorem pass_T (hL : ALay w nv M A)
    (hin : ∀ x < M, M0 (A.IB + (x + x)) = eu H x ∧ M0 (A.IB + (x + x) + 1) = ev H x)
    (hrin : ∀ x < M, R0 (A.RB + x) = capx H x) :
    Triple w p ω (AI H A M0 R0 P0 0) (.loop (.bin .lt (.reg 70) (.reg 69)) (body A nv))
      (fun o st => o = .normal ∧ AI H A M0 R0 P0 M st) (M * 204 + 4) :=
  Boruvka.for_triple hL.hw (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ hj => body_T hL hin hrin hj)

lemma memF_zero {TB ZE PR : ℕ} :
    memF H TB ZE PR M0 0 = fun a => if TB ≤ a ∧ a < TB + nv * nv then 0 else M0 a := by
  funext a
  unfold memF
  simp only [tabv_zero, rk_zero, mul_zero, add_zero]
  split_ifs <;> first | rfl | omega

lemma rmemF_zero {CAP : ℕ} : rmemF H CAP R0 0 = R0 := by
  funext a
  unfold rmemF
  simp only [rk_zero, add_zero]
  split_ifs <;> first | rfl | omega

variable (A M0 R0 P0) in
/-- The clearing invariant after `i` entries. -/
def CJ (nv i : ℕ) (st : State) : Prop :=
  st.regs 68 = i ∧ st.regs 67 = nv * nv ∧
    st.mem = (fun a => if A.TB ≤ a ∧ a < A.TB + i then 0 else M0 a) ∧ st.rmem = R0 ∧ st.pos = P0

theorem clr_T (hw1 : 1 < 2 ^ w) (hTB : A.TB + nv * nv < 2 ^ w) {i : ℕ} (hi : i < nv * nv) :
    Triple w p ω (CJ A M0 R0 P0 nv i) (clrBody A)
      (fun o st => o = .normal ∧ CJ A M0 R0 P0 nv (i + 1) st) 10 := by
  refine Boruvka.lift fun st ⟨h68, h67, hm, hr, hp⟩ => ?_
  have b1 : A.TB < 2 ^ w := by omega
  have b2 : A.TB + i < 2 ^ w := by omega
  have b3 : i + 1 < 2 ^ w := by omega
  have b0 : 0 < 2 ^ w := by omega
  unfold clrBody
  refine triple_cost_mono (T_seq (T_store (x := A.TB + i) (v := 0)
    (by simp [Expr.eval, BinOp.eval, h68, b1, b2]) (by simp [Expr.eval, b0]))
    (T_fin (T_assign (v := i + 1) (by simp [Expr.eval, BinOp.eval, h68, b3, hw1]))
      ⟨rfl, by simp, by simp [h67], ?_, hr, hp⟩)) (by simp [Expr.size])
  funext a
  simp only [Function.update_apply, hm]
  split_ifs <;> first | rfl | omega

/-- The cost bound of the aggregation program: `O(M + nv²)`. -/
def aggCost (nv M : ℕ) : ℕ := 14 * (nv * nv) + 204 * M + 40

/-- **The aggregation program's run.** From any state whose word memory `M0` holds the edge ends
of `H` at `IB` and whose real memory `R0` holds the capacities at `RB`, `aggProg` halts normally
in the state described by `AI … M` (rank-labelled pair table, pair ends, pair ids, original
capacities and summed pair capacities), at cost `≤ 14 nv² + 204 M + 40`. -/
theorem aggProg_triple (hL : ALay w nv M A)
    (hin : ∀ x < M, M0 (A.IB + (x + x)) = eu H x ∧ M0 (A.IB + (x + x) + 1) = ev H x)
    (hrin : ∀ x < M, R0 (A.RB + x) = capx H x) :
    Triple w p ω (fun st => st.mem = M0 ∧ st.rmem = R0 ∧ st.pos = P0) (aggProg A nv M)
      (fun o st => o = .normal ∧ AI H A M0 R0 P0 M st) (aggCost nv M) := by
  refine Boruvka.lift fun st ⟨hm, hr, hp⟩ => ?_
  have hw1 := hL.hw
  have hTB := hL.w_tb
  have hMw : M < 2 ^ w := by have := hL.w_ib; omega
  have hnn : nv * nv < 2 ^ w := by omega
  have b0 : 0 < 2 ^ w := by omega
  have hclr := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := CJ A M0 R0 P0 nv) (r := 68)
    (rb := 67) (N := nv * nv) (b := 10) hw1 (fun _ _ h => ⟨h.1, h.2.1⟩)
    (fun _ hi => clr_T hw1 hTB hi)
  unfold aggProg
  refine triple_cost_mono (T_seq (T_assign (v := 0) (by simp [Expr.eval, b0]))
    (T_seq (T_assign (v := nv * nv) (by simp [Expr.eval, hnn]))
    (triple_seq (B₂ := M * 204 + 20) (triple_conseq hclr (fun x hx => by
        subst hx; exact ⟨by simp, by simp, by funext a; simp [hm], hr, hp⟩)
      (fun _ _ h => h) le_rfl) (Boruvka.lift fun x hx => ?_)))) ?_
  · obtain ⟨-, -, hxm, hxr, hxp⟩ := hx
    refine triple_cost_mono (T_seq (T_assign (v := 0) (by simp [Expr.eval, b0]))
      (T_seq (T_assign (v := M) (by simp [Expr.eval, hMw]))
      (T_seq (T_assign (v := 0) (by simp [Expr.eval, b0]))
      (T_seq (T_assign (v := 0) (by simp [Expr.eval, b0]))
      (triple_conseq (pass_T (P0 := P0) hL hin hrin) (fun y hy => by
        subst hy
        refine ⟨by simp, by simp, by simp [rk_zero], by simp [rk_zero], ?_, ?_, hxp⟩
        · rw [memF_zero]; exact hxm
        · rw [rmemF_zero]; exact hxr) (fun _ _ h => h) le_rfl))))) (by simp [Expr.size]; omega)
  · simp [Expr.size, aggCost]; ring_nf; omega

/-- **The aggregation program runs deterministically** (it draws no bits): on every bit stream it
halts normally in the same state, described by `AI … M`, at cost `≤ aggCost nv M`. -/
theorem aggProg_run (hL : ALay w nv M A) (Y : State)
    (hin : ∀ x < M, Y.mem (A.IB + (x + x)) = eu H x ∧ Y.mem (A.IB + (x + x) + 1) = ev H x)
    (hrin : ∀ x < M, Y.rmem (A.RB + x) = capx H x) :
    ∃ Y' c, (∀ ω', Section10.DepthRun.runS w p (aggProg A nv M) Y ω' = some (.normal, Y', c)) ∧
      c ≤ aggCost nv M ∧ AI H A Y.mem Y.rmem Y.pos M Y' := by
  have h := aggProg_triple (w := w) (p := p) (ω := fun _ => false) (P0 := Y.pos) hL hin hrin
  obtain ⟨o, Y', c, ⟨ho, hI⟩, hc, hrun⟩ := Section10.DepthInterface.triple_runS
    (aggProg_noFlip A nv M) (triple_conseq h (fun st hst => by subst hst; exact ⟨rfl, rfl, rfl⟩)
      (fun _ _ h => h) le_rfl)
  subst ho
  exact ⟨Y', c, hrun, hc, hI⟩

end Main

end

end ExactMinCut.AggProgram

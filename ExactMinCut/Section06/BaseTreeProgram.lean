import Mathlib
import ExactMinCut.Section06.BaseProgram
import ExactMinCut.Section06.Base_Distribution
import ExactMinCut.Section10.LevelProgram

/-!
# Section 6 after the forests: uniform index, representatives, returned tree

Paper reference: §6.3–6.4: "The algorithm chooses a fresh uniform member of the … prefix" and
"each aggregate pair is replaced by an original edge chosen with probability proportional to its
capacity". `Section06/Base_Distribution.lean` models this as `tail`: a uniform index `j < k`, then
independent proportional representatives `r : E → O` for **all** pairs (`repLaw`), returning
`tree = (acc j).image r`.

This file gives the reader (fair-bit) implementation of `tail`, proves its exact law, and implements
it on the machine with exact law.

* `seqR` / `seqPMF`: a list of independent readers and its law (`hasLaw_seqR_map`),
  with the product formula `seqPMF_ofFn` and the identity `seqPMF_finRange_eq_pi`.
* `repOneR f`: the proportional representative of pair `f` by the sequential exact-ratio-coin
  selection of `ForestProgram` (`selR`) over the capacity list masked to `f`; **exact law**
  `repPMF f` (`hasLaw_repOneR`).
* `repsR`: the representatives of all pairs; **exact law `repLaw`** (`hasLaw_repsR`).
* `idxR k B`: the uniform index (`LevelProgram.uniformU`, exact), `pure 0` when `k = 0`, exact law
  `idxLaw k` (`hasLaw_idxR`).
* `tailTreeR st k B`: index, representatives, returned tree; **its law is exactly the law of
  `tree` under `tail`** (`hasLaw_tailTreeR`).
* `condTreeR`: the §6.3 process (`procR`) followed by `tailTreeR`; **`full_tree_law`**: the law of
  `tree` under `full` is the scale law bound with the exact law of `condTreeR` at each scale.

**Machine level.**
* `maskProg` / `mask_loop`: the capacity list of the current pair and its exact mass
  (`∑ k<mo, wv = pcap`, `sum_wv`).
* `repProg`: for every pair, mask then run `ForestProgram.selProg`; `rep_loop`, `rep_run`
  (position, memory and register frames); **`repProg_law`: the representatives the machine records
  have exactly the law `repLaw`** (no error term, `law_exact`).
* `outProg`: clear the output flags, then set the flag of the decoded representative of every pair
  whose flag in the selected forest (`A + idx·m + g`, the `EncU` layout of `BaseProgram`) is `1`;
  `out_run`: the output is exactly `(forest idx).image (representatives)`.
* `tailProg = uniProg; repProg; outProg`: **`tailProg_law`**: for `0 < k`, the machine's returned
  tree has exactly the law `tailTreePMF` of `tree` under `tail` given the forest state (no error
  term). `flags_of_encU`: the forest flags `tailProg` reads are those `baseProg` leaves (`EncU`).

**Not covered (honest).**
* `kOf = ⌊199 (L λ/U)/400⌋` depends on `λ`; the paper's algorithm instead picks a uniform member of
  the *actually completed* prefix. The programs take `k` as an input register; matching the paper's
  index choice needs a separate argument not given here. `k = 0` is not handled on the machine.
* The bridge from `MAOrder`'s `lo` output to `ForestProgram`'s `LO` layout (copy loop) is not done.
* `baseProg` and `tailProg` are not chained into one machine program with a single law statement
  (the bridge lemma `flags_of_encU` gives the memory interface; register setup and the memory
  layout of both programs together are not discharged). The scale selection is not chained either.
* The pair index `g` is the natural index of `Fin m`, and the original edges are `Fin mo` with the
  pair of `a` given as a table at `PR + a`; aggregating an arbitrary original multigraph into this
  form on the machine is not done.
-/

namespace ExactMinCut.Section06.BaseTreeProgram

open MeasureTheory Finset ExactMinCut.Section08
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section06.ForestProgram
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Sequences of independent readers -/

section Seq

variable {α : Type}

/-- Run the readers one after the other. -/
def seqR : List (Reader α) → Reader (List α)
  | [] => Reader.pure []
  | r :: rs => Reader.bind r fun a => Reader.map (a :: ·) (seqR rs)

/-- The product law of a list of laws. -/
def seqPMF : List (PMF α) → PMF (List α)
  | [] => PMF.pure []
  | μ :: μs => μ.bind fun a => (seqPMF μs).map (a :: ·)

theorem hasLaw_seqR_map [Countable α] {β : Type} (R : β → Reader α) (M : β → PMF α)
    (h : ∀ x, (R x).HasLaw (M x)) : ∀ l : List β, (seqR (l.map R)).HasLaw (seqPMF (l.map M))
  | [] => hasLaw_pure _
  | x :: l => hasLaw_bind (h x) fun _ => hasLaw_map _ (hasLaw_seqR_map R M h l)

lemma seqPMF_cons_cons (μ : PMF α) (μs : List (PMF α)) (a : α) (l : List α) :
    seqPMF (μ :: μs) (a :: l) = μ a * seqPMF μs l := by
  classical
  rw [seqPMF, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single l]
    · simp
    · intro l' hl'
      simp [Ne.symm hl']
  · intro a' ha'
    rw [PMF.map_apply]
    simp [Ne.symm ha']

lemma seqPMF_cons_nil (μ : PMF α) (μs : List (PMF α)) : seqPMF (μ :: μs) [] = 0 := by
  classical
  rw [seqPMF, PMF.bind_apply]
  simp [PMF.map_apply]

lemma seqPMF_nil_cons (a : α) (l : List α) : seqPMF ([] : List (PMF α)) (a :: l) = 0 := by
  simp [seqPMF, PMF.pure_apply]

lemma seqPMF_len : ∀ (μs : List (PMF α)) (l : List α), l.length ≠ μs.length → seqPMF μs l = 0
  | [], [], h => absurd rfl h
  | [], a :: l, _ => seqPMF_nil_cons a l
  | μ :: μs, [], _ => seqPMF_cons_nil μ μs
  | μ :: μs, a :: l, h => by
    rw [seqPMF_cons_cons, seqPMF_len μs l (by simpa using h), mul_zero]

/-- **Product formula.** -/
theorem seqPMF_ofFn : ∀ (m : ℕ) (M : Fin m → PMF α) (g : Fin m → α),
    seqPMF ((List.finRange m).map M) (List.ofFn g) = ∏ i, M i (g i)
  | 0, M, g => by simp [seqPMF]
  | m + 1, M, g => by
    rw [List.finRange_succ, List.map_cons, List.map_map, List.ofFn_succ, seqPMF_cons_cons,
      seqPMF_ofFn m (M ∘ Fin.succ) (fun i => g i.succ), Fin.prod_univ_succ]
    rfl

/-- The product law on functions. -/
def piPMF {m : ℕ} (M : Fin m → PMF α) [Fintype α] : PMF (Fin m → α) :=
  PMF.ofFintype (fun g => ∏ i, M i (g i)) (by
    rw [← Fintype.prod_sum (fun i a => M i a)]
    exact prod_eq_one fun i _ => by
      have h := (M i).tsum_coe
      rwa [tsum_fintype] at h)

/-- **The sequence law is the product law, written as a list.** -/
theorem seqPMF_finRange_eq_pi [Fintype α] {m : ℕ} (M : Fin m → PMF α) :
    seqPMF ((List.finRange m).map M) = (piPMF M).map List.ofFn := by
  classical
  ext l
  rw [PMF.map_apply]
  by_cases hl : l.length = m
  · set g : Fin m → α := fun i => l[i.1]'(by omega) with hg
    have hl' : l = List.ofFn g :=
      List.ext_getElem (by simp [hl]) (fun i h1 h2 => by simp [hg])
    rw [tsum_eq_single g]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hl'), hl', seqPMF_ofFn]
      simp [piPMF]
    · intro g' hg'
      exact ite_eq_right_of_eq_false _ _
        (eq_false fun h => hg' (List.ofFn_injective (h.symm.trans hl')))
  · rw [seqPMF_len _ _ (by simpa using hl)]
    symm
    exact ENNReal.tsum_eq_zero.2 fun g =>
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hl (by rw [h]; simp))

end Seq

/-! ### Proportional representatives -/

section Reps

variable {m mo : ℕ} (pair : Fin mo → Fin m) (c : Fin mo → ℝ)

/-- The capacities masked to the pair `f`. -/
def wsF (f : Fin m) : List ℝ := List.ofFn fun a => if pair a = f then c a else 0

lemma wt_wsF_lt (f : Fin m) {j : ℕ} (hj : j < mo) :
    wt (wsF pair c f) j = if pair ⟨j, hj⟩ = f then c ⟨j, hj⟩ else 0 := by
  simp [wt, wsF, List.getD_eq_getElem?_getD, hj]

lemma wt_wsF_ge (f : Fin m) {j : ℕ} (hj : mo ≤ j) : wt (wsF pair c f) j = 0 := by
  have : ¬ j < mo := by omega
  simp [wt, wsF, List.getD_eq_getElem?_getD, this]

lemma sum_wsF (f : Fin m) : (wsF pair c f).sum = pcap pair c f := by
  rw [wsF, List.sum_ofFn, pcap, sum_filter]

variable {pair c}

lemma valid_wsF (hc : ∀ a, 0 < c a) (f : Fin m) : Valid (wsF pair c f) (pcap pair c f) := by
  refine ⟨fun x hx => ?_, (sum_wsF pair c f).le⟩
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
  split_ifs
  · exact (hc a).le
  · exact le_rfl

/-- Decoding the selection's output (a fixed default for `none` and out-of-range indices). -/
def decO (a0 : Fin mo) : Option ℕ → Fin mo
  | some j => if h : j < mo then ⟨j, h⟩ else a0
  | none => a0

/-- The representative of `f`: the proportional selection. -/
def repOneR (a0 : Fin mo) (f : Fin m) : Reader (Fin mo) :=
  Reader.map (decO a0) (selR 0 (wsF pair c f) (pcap pair c f))

/-- The law of the representative of `f`. -/
def repPMF (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (f : Fin m) : PMF (Fin mo) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (repProb pair c f a)) (sum_q hc hsurj f)

lemma selPMF_wsF_some (hc : ∀ a, 0 < c a) (f : Fin m) (j : ℕ) :
    selPMF 0 (wsF pair c f) (pcap pair c f) (some j) =
      if h : j < mo then ENNReal.ofReal (repProb pair c f ⟨j, h⟩) else 0 := by
  have := selPMF_some (wsF pair c f) 0 (pcap pair c f) (valid_wsF hc f) j
  rw [zero_add] at this
  rw [this]
  split_ifs with h
  · rw [wt_wsF_lt pair c f h, repProb]
    split_ifs <;> simp
  · rw [wt_wsF_ge pair c f (not_lt.1 h)]; simp

lemma selPMF_wsF_none (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (f : Fin m) :
    selPMF 0 (wsF pair c f) (pcap pair c f) none = 0 := by
  have htot := PMF.tsum_coe (selPMF 0 (wsF pair c f) (pcap pair c f))
  rw [tsum_option] at htot
  have hs : ∑' j : ℕ, selPMF 0 (wsF pair c f) (pcap pair c f) (some j) = 1 := by
    simp_rw [selPMF_wsF_some hc f]
    rw [tsum_eq_sum (s := range mo) (fun j hj => by simp [Finset.mem_range.not.1 hj])]
    rw [← sum_q hc hsurj f, Finset.sum_range (fun j => if h : j < mo then
      ENNReal.ofReal (repProb pair c f ⟨j, h⟩) else 0)]
    exact Finset.sum_congr rfl fun a _ => by simp [a.isLt]
  rw [hs] at htot
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 (htot.trans (zero_add 1).symm)

theorem hasLaw_repOneR (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (a0 : Fin mo)
    (f : Fin m) : (repOneR (pair := pair) (c := c) a0 f).HasLaw (repPMF hc hsurj f) := by
  refine (hasLaw_map (decO a0) (hasLaw_selR _ 0 _ (valid_wsF hc f))).congr ?_
  ext a
  classical
  rw [PMF.map_apply, tsum_option, selPMF_wsF_none hc hsurj f, ite_self, zero_add,
    tsum_eq_single (a : ℕ)]
  · simp [decO, a.isLt, selPMF_wsF_some hc f, repPMF]
  · intro j hj
    rw [selPMF_wsF_some hc f]
    by_cases h : j < mo
    · have : a ≠ ⟨j, h⟩ := fun he => hj (by rw [he])
      simp [decO, h, this]
    · simp [h]

/-- The representatives of all pairs, as a function. -/
def toFun (a0 : Fin mo) (l : List (Fin mo)) : Fin m → Fin mo := fun f => l.getD f a0

/-- **The representatives of all pairs.** -/
def repsR (a0 : Fin mo) : Reader (Fin m → Fin mo) :=
  Reader.map (toFun a0) (seqR ((List.finRange m).map (repOneR (pair := pair) (c := c) a0)))

lemma piPMF_repPMF (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) :
    piPMF (repPMF hc hsurj) = repLaw hc hsurj := by
  ext r
  simp [piPMF, repPMF, repLaw]

/-- **The representatives have exactly the law `repLaw`.** -/
theorem hasLaw_repsR (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (a0 : Fin mo) :
    (repsR (pair := pair) (c := c) a0).HasLaw (repLaw hc hsurj) := by
  have h := hasLaw_map (toFun (m := m) a0)
    (hasLaw_seqR_map (repOneR (pair := pair) (c := c) a0) (repPMF hc hsurj)
      (hasLaw_repOneR hc hsurj a0) (List.finRange m))
  refine h.congr ?_
  rw [seqPMF_finRange_eq_pi, PMF.map_comp, ← piPMF_repPMF hc hsurj]
  have : toFun (m := m) a0 ∘ List.ofFn = id := by
    funext g f
    simp [toFun, List.getD_eq_getElem?_getD]
  rw [this, PMF.map_id]

end Reps

/-! ### The uniform index -/

section Idx

/-- The uniform index (`k = 0`: index `0`). -/
def idxR (k B : ℕ) : Reader ℕ := if 0 < k then Section10.LevelProgram.uniformU k B else
  Reader.pure 0

theorem hasLaw_idxR {k B : ℕ} (hk : k ≤ 2 ^ B) : (idxR k B).HasLaw (idxLaw k) := by
  unfold idxR idxLaw
  by_cases h : 0 < k
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    refine (Section10.LevelProgram.hasLaw_uniformU h hk).congr ?_
    ext i
    rw [Section10.LevelProgram.unifPMF_apply, PMF.uniformOfFinset_apply]
    simp
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    exact hasLaw_pure 0

end Idx

/-! ### Index, representatives, returned tree -/

section Tail

variable {m mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

/-- **The tail of §6, from fair bits**: index, representatives, the returned tree. -/
def tailTreeR (st : PState (Fin m)) (k B : ℕ) (a0 : Fin mo) : Reader (Finset (Fin mo)) :=
  Reader.bind (idxR k B) fun j =>
    Reader.map (fun r => (st.acc j).image r) (repsR (pair := pair) (c := c) a0)

/-- The law of the returned tree under `tail`. -/
def tailTreePMF (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (st : PState (Fin m))
    (k : ℕ) : PMF (Finset (Fin mo)) :=
  (idxLaw k).bind fun j => (repLaw hc hsurj).map fun r => (st.acc j).image r

theorem hasLaw_tailTreeR (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    (st : PState (Fin m)) {k B : ℕ} (hk : k ≤ 2 ^ B) (a0 : Fin mo) :
    (tailTreeR (pair := pair) (c := c) st k B a0).HasLaw (tailTreePMF hc hsurj st k) :=
  hasLaw_bind (hasLaw_idxR hk) fun _ => hasLaw_map _ (hasLaw_repsR hc hsurj a0)

end Tail

/-! ### Identification with `full` -/

section Full

variable {n m mo : ℕ} {S : Type} [Nonempty (Fin n)]
  (G : Graph.Multigraph (Fin n) (Fin m)) (L : ℕ) {ord : Fin n → ℕ}
  (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
  (hsimple : Simple G) (hV : 1 < Fintype.card (Fin n)) (μS : PMF S) (Uof : S → ℝ)
  (hpos : ∀ s, 0 < Uof s) {pair : Fin mo → Fin m} {c : Fin mo → ℝ} (hc : ∀ a, 0 < c a)
  (hsurj : Function.Surjective pair)

/-- `tree` under `tail` is `tailTreePMF`. -/
lemma tail_map_tree (s : S) (st : PState (Fin m)) :
    (tail G L Uof hc hsurj (s, st)).map tree = tailTreePMF hc hsurj st (kOf G L Uof s) := by
  unfold tail tailTreePMF
  rw [PMF.map_bind]
  congr 1
  funext j
  rw [PMF.map_comp]
  congr 1
  funext r
  ext x
  simp [tree]

/-- **The law of the returned tree under `full`**: at each scale `s`, the §6.3 process at scale
`Uof s` followed by the tail. -/
theorem full_tree_law :
    (full G L hinj hloop hsimple hV μS Uof hpos hc hsurj).map tree =
      μS.bind fun s => (lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
        ((Fintype.card (Fin n) - 1) * L)).bind fun st =>
          tailTreePMF hc hsurj st (kOf G L Uof s) := by
  unfold full joint
  rw [PMF.map_bind, PMF.bind_bind]
  congr 1
  funext s
  rw [PMF.bind_map]
  congr 1
  funext st
  exact tail_map_tree G L Uof hc hsurj s st

/-- **The tree reader at a scale**: the `t = (n−1)L` certificate choices of §6.3 at scale `U`
(`iidR (certR …)`), inserted (`runChoices`), then the tail with prefix length `k`. -/
def condTreeR (U : ℝ) (k B : ℕ) (a0 : Fin mo) : Reader (Finset (Fin mo)) :=
  Reader.bind (iidR (certR G ord U) ((Fintype.card (Fin n) - 1) * L)) fun l =>
    tailTreeR (pair := pair) (c := c) (runChoices G L PState.empty l) k B a0

/-- **Exact law of the tree reader at scale `s`.** With `k = kOf s` it is the conditional law of
`tree` under `full` given the scale `s` (`full_tree_law`). -/
theorem hasLaw_condTreeR (s : S) {B : ℕ} (hk : kOf G L Uof s ≤ 2 ^ B) (a0 : Fin mo) :
    (condTreeR G L (ord := ord) (pair := pair) (c := c) (Uof s) (kOf G L Uof s) B a0).HasLaw
      ((lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
        ((Fintype.card (Fin n) - 1) * L)).bind fun st =>
          tailTreePMF hc hsurj st (kOf G L Uof s)) := by
  have h := hasLaw_bind (hasLaw_iidR (hasLaw_certR hinj hloop hsimple hV (hpos s))
    ((Fintype.card (Fin n) - 1) * L)) fun l =>
      hasLaw_tailTreeR hc hsurj (runChoices G L PState.empty l) hk a0
  refine h.congr ?_
  rw [← lawFrom_empty G L _ _, ← iid_map_run G L _ _ PState.empty, PMF.bind_map]
  rfl

/-- **Exact law of `tree` under `full`, from fair bits**: the scale law bound with the readers
`condTreeR` at `k = kOf s`. -/
theorem full_tree_law_reader {B : ℕ} (hk : ∀ s, kOf G L Uof s ≤ 2 ^ B) (a0 : Fin mo) :
    ∃ ν : S → PMF (Finset (Fin mo)),
      (∀ s, (condTreeR G L (ord := ord) (pair := pair) (c := c) (Uof s) (kOf G L Uof s) B
        a0).HasLaw (ν s)) ∧
      (full G L hinj hloop hsimple hV μS Uof hpos hc hsurj).map tree = μS.bind ν :=
  ⟨_, fun s => hasLaw_condTreeR G L hinj hloop hsimple hV Uof hpos hc hsurj s (hk s) a0,
    full_tree_law G L hinj hloop hsimple hV μS Uof hpos hc hsurj⟩

end Full

/-! ### Expected bits of the representatives -/

section Bits

theorem EBits_seqR_map {α β : Type} [Countable α] (R : β → Reader α) (M : β → PMF α)
    (h : ∀ x, (R x).HasLaw (M x)) {B : ℝ≥0∞} (hB : ∀ x, EBits (R x) ≤ B) :
    ∀ l : List β, EBits (seqR (l.map R)) ≤ l.length * B
  | [] => by simp [seqR, EBits_pure]
  | x :: l => by
    have hdet : ∀ a, (Reader.map (a :: ·) (seqR (l.map R))).Det :=
      fun a => (hasLaw_map _ (hasLaw_seqR_map R M h l)).1
    rw [List.map_cons, seqR, EBits_bind (h x) hdet]
    have hrest : ∀ a, EBits (Reader.map (a :: ·) (seqR (l.map R))) ≤ l.length * B := fun a => by
      rw [EBits_map _ (hasLaw_seqR_map R M h l)]; exact EBits_seqR_map R M h hB l
    have hsum : ∑' a, M x a * EBits (Reader.map (a :: ·) (seqR (l.map R))) ≤ l.length * B :=
      calc ∑' a, M x a * EBits (Reader.map (a :: ·) (seqR (l.map R)))
          ≤ ∑' a, M x a * (l.length * B) :=
            ENNReal.tsum_le_tsum fun a => by gcongr; exact hrest a
        _ = l.length * B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc EBits (R x) + ∑' a, M x a * EBits (Reader.map (a :: ·) (seqR (l.map R)))
        ≤ B + l.length * B := add_le_add (hB x) hsum
      _ = ((x :: l).length : ℝ≥0∞) * B := by simp; ring

variable {m mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

theorem EBits_repsR (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (a0 : Fin mo) :
    EBits (repsR (pair := pair) (c := c) a0) ≤ m * (2 * mo) := by
  unfold repsR
  rw [EBits_map _ (hasLaw_seqR_map _ _ (hasLaw_repOneR hc hsurj a0) _)]
  have hB : ∀ f : Fin m, EBits (repOneR (pair := pair) (c := c) a0 f) ≤ 2 * mo := by
    intro f
    unfold repOneR
    rw [EBits_map _ (hasLaw_selR _ 0 _ (valid_wsF hc f))]
    refine (EBits_selR _ 0 _ (valid_wsF hc f)).trans ?_
    simp [wsF]
  have := EBits_seqR_map _ _ (hasLaw_repOneR hc hsurj a0) hB (List.finRange m)
  simpa using this

end Bits

/-! ### Machine level: the representatives of all pairs -/

section Machine

open ExactMinCut.Model ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section04
  ExactMinCut.Section05

variable {w : ℕ} {p : Program} {m mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

/-- The capacity of original edge `k` masked to the pair with index `f`. -/
def wv (pair : Fin mo → Fin m) (c : Fin mo → ℝ) (f k : ℕ) : ℝ :=
  if h : k < mo then (if (pair ⟨k, h⟩ : ℕ) = f then c ⟨k, h⟩ else 0) else 0

lemma wt_wsF_eq_wv (f : Fin m) (k : ℕ) : wt (wsF pair c f) k = wv pair c f k := by
  by_cases h : k < mo
  · rw [wt_wsF_lt pair c f h]; simp [wv, h, Fin.ext_iff]
  · rw [wt_wsF_ge pair c f (by omega)]; simp [wv, h]

lemma sum_wv (f : Fin m) : ∑ k ∈ range mo, wv pair c f k = pcap pair c f := by
  rw [← sum_wsF pair c f, wsF, List.sum_ofFn, Finset.sum_range]
  refine sum_congr rfl fun a _ => ?_
  simp [wv, a.isLt, Fin.ext_iff]

/-- One original edge `k` (register `71`): load its pair (word memory `PR + k`, `PR` in register
`73`); if it is the current pair `f` (register `70`) take its capacity (real memory `CAP + k`, `CAP`
in register `75`), else `0`; store it at real memory `WS + k` (`WS` in register `22`) and add it to
the mass (real register `5`). -/
def maskBody : Stmt :=
  .seq (.assign 74 (.load (.bin .add (.reg 73) (.reg 71))))
  (.seq (.cond (.bin .eq (.reg 74) (.reg 70))
      (.rassign 30 (.load (.bin .add (.reg 75) (.reg 71)))) (.rassign 30 .zero))
  (.seq (.rstore (.bin .add (.reg 22) (.reg 71)) (.reg 30))
  (.seq (.rassign 5 (.add (.reg 5) (.reg 30)))
  (.assign 71 (.bin .add (.reg 71) (.const 1))))))

/-- The masking loop over the `mo` original edges (`mo` in register `21`). -/
def maskLoop : Stmt := .loop (.bin .lt (.reg 71) (.reg 21)) maskBody

/-- **Masking**: the weight list of the current pair and its mass. -/
def maskProg : Stmt := .seq (.assign 71 (.const 0)) (.seq (.rassign 5 .zero) maskLoop)

/-- Invariant of the masking loop after `a` original edges. -/
structure MInv (mo WS PR CAP f : ℕ) (pair : Fin mo → Fin m) (c : Fin mo → ℝ) (a : ℕ)
    (st : State) : Prop where
  r70 : st.regs 70 = f
  r71 : st.regs 71 = a
  r21 : st.regs 21 = mo
  r22 : st.regs 22 = WS
  r73 : st.regs 73 = PR
  r75 : st.regs 75 = CAP
  rr5 : st.rregs 5 = ∑ k ∈ range a, wv pair c f k
  done : ∀ k < a, st.rmem (WS + k) = wv pair c f k
  prs : ∀ k (h : k < mo), st.mem (PR + k) = (pair ⟨k, h⟩ : ℕ)
  caps : ∀ k (h : k < mo), st.rmem (CAP + k) = c ⟨k, h⟩

theorem mask_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {WS PR CAP f : ℕ}
    (hWS : WS + mo < 2 ^ w) (hPR : PR + mo < 2 ^ w) (hCAP : CAP + mo ≤ WS) :
    ∀ (r a : ℕ) (st : State), MInv mo WS PR CAP f pair c a st → a + r = mo →
      ∃ st' cst, Run w p maskLoop st ω st' cst ∧ MInv mo WS PR CAP f pair c mo st' ∧
        st'.pos = st.pos ∧ st'.mem = st.mem ∧
        (∀ x, x < WS + a ∨ WS + mo ≤ x → st'.rmem x = st.rmem x) ∧
        (∀ r', r' ≠ 71 → r' ≠ 74 → st'.regs r' = st.regs r') ∧
        (∀ r', r' ≠ 5 → r' ≠ 30 → st'.rregs r' = st.rregs r') ∧
        cst ≤ 40 * r + 4
  | 0, a, st, hI, hr => by
    have h1 := pow_pos_one hw
    obtain rfl : a = mo := by omega
    have hg : (Expr.bin .lt (.reg 71) (.reg 21)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, hI.r71, hI.r21]
    exact ⟨st, _, Run.loop_exit hg, hI, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, by simp [Expr.size]⟩
  | r + 1, a, st, hI, hr => by
    have h1 := pow_pos_one hw
    have hw0 : 0 < w := by omega
    have ham : a < mo := by omega
    have hg : (Expr.bin .lt (.reg 71) (.reg 21)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, hI.r71, hI.r21, ham, h1]
    set x : ℕ := (pair ⟨a, ham⟩ : ℕ) with hx
    set v : ℝ := wv pair c f a with hv
    set t1 : State := { st with regs := Function.update st.regs 74 x } with ht1
    set t2 : State := { t1 with rregs := Function.update t1.rregs 30 v } with ht2
    set t3 : State := { t2 with rmem := Function.update t2.rmem (WS + a) v
                                touched := t2.touch (WS + a) } with ht3
    set t4 : State := { t3 with rregs := Function.update t3.rregs 5 (st.rregs 5 + v) } with ht4
    set t5 : State := { t4 with regs := Function.update t4.regs 71 (a + 1) } with ht5
    have q1 : Run w p (.assign 74 (.load (.bin .add (.reg 73) (.reg 71)))) st ω t1 5 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 74) (ω := ω) (st := st)
        (e := .load (.bin .add (.reg 73) (.reg 71))) (v := x)
        (by simp [Expr.eval, BinOp.eval, hI.r73, hI.r71, show PR + a < 2 ^ w by omega,
          hI.prs a ham, x])
    have q2 : ∃ c2, c2 ≤ 9 ∧ Run w p (.cond (.bin .eq (.reg 74) (.reg 70))
        (.rassign 30 (.load (.bin .add (.reg 75) (.reg 71)))) (.rassign 30 .zero)) t1 ω t2 c2 := by
      by_cases hxf : x = f
      · have hvv : v = c ⟨a, ham⟩ := by
          simp only [hv, wv, ham, ↓reduceDIte]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hxf)]
        have q := Run.rassign (w := w) (p := p) (r := 30) (ω := ω) (st := t1)
          (e := .load (.bin .add (.reg 75) (.reg 71))) (v := v)
          (by simp [RExpr.eval, Expr.eval, BinOp.eval, t1, hI.r75, hI.r71,
            show CAP + a < 2 ^ w by omega, hI.caps a ham, hvv])
        refine ⟨_, ?_, Run.cond (v := 1)
          (by simp [Expr.eval, BinOp.eval, t1, hI.r70, hxf, h1]) (by simpa using q)⟩
        simp [Expr.size, RExpr.size]
      · have hvv : v = 0 := by
          simp only [hv, wv, ham, ↓reduceDIte]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hxf)]
        have q := Run.rassign (w := w) (p := p) (r := 30) (ω := ω) (st := t1) (e := .zero)
          (v := v) (by simp [RExpr.eval, hvv])
        refine ⟨_, ?_, Run.cond (v := 0)
          (by simp [Expr.eval, BinOp.eval, t1, hI.r70, hxf]) (by simpa using q)⟩
        simp [Expr.size, RExpr.size]
    obtain ⟨c2, hc2, q2⟩ := q2
    have q3 : Run w p (.rstore (.bin .add (.reg 22) (.reg 71)) (.reg 30)) t2 ω t3 5 := by
      simpa [Expr.size, RExpr.size] using run_rstore (w := w) (p := p) (ω := ω) (st := t2)
        (a := .bin .add (.reg 22) (.reg 71)) (e := .reg 30) (x := WS + a) (v := v)
        (by simp [Expr.eval, BinOp.eval, t2, t1, hI.r22, hI.r71, show WS + a < 2 ^ w by omega])
        (by simp [RExpr.eval, t2])
    have q4 : Run w p (.rassign 5 (.add (.reg 5) (.reg 30))) t3 ω t4 4 := by
      simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 5) (ω := ω) (st := t3)
        (e := .add (.reg 5) (.reg 30)) (v := st.rregs 5 + v) (by simp [RExpr.eval, t3, t2, t1])
    have q5 : Run w p (.assign 71 (.bin .add (.reg 71) (.const 1))) t4 ω t5 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 71) (ω := ω) (st := t4)
        (e := .bin .add (.reg 71) (.const 1)) (v := a + 1)
        (by simp [Expr.eval, BinOp.eval, t4, t3, t2, t1, hI.r71, h1,
          show a + 1 < 2 ^ w by omega])
    have rbody : Run w p maskBody st ω t5 _ := q1.seq (q2.seq (q3.seq (q4.seq q5)))
    have hrm : ∀ y, y ≠ WS + a → t5.rmem y = st.rmem y := fun y hy => by
      simp [t5, t4, t3, t2, t1, Function.update_of_ne hy]
    have hI5 : MInv mo WS PR CAP f pair c (a + 1) t5 := by
      refine ⟨by simp [t5, t4, t3, t2, t1, hI.r70], by simp [t5],
        by simp [t5, t4, t3, t2, t1, hI.r21], by simp [t5, t4, t3, t2, t1, hI.r22],
        by simp [t5, t4, t3, t2, t1, hI.r73], by simp [t5, t4, t3, t2, t1, hI.r75], ?_,
        fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · simp [t5, t4, hI.rr5, Finset.sum_range_succ, hv]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · rw [hrm _ (by omega)]; exact hI.done k hk
        · simp [t5, t4, t3, hv]
      · simpa [t5, t4, t3, t2, t1] using hI.prs k hk
      · rw [hrm _ (by omega)]; exact hI.caps k hk
    obtain ⟨st', c', hr', hI', hpos', hmem', hrm', hregs', hrregs', hc'⟩ :=
      mask_loop hw hWS hPR hCAP r (a + 1) t5 hI5 (by omega)
    refine ⟨st', _, Run.loop_iter hg one_ne_zero rbody hr', hI', ?_, ?_, fun y hy => ?_,
      fun r' h71 h74 => ?_, fun r' h5 h30 => ?_, ?_⟩
    · rw [hpos']
    · rw [hmem']
    · rw [hrm' y (by omega), hrm y (by omega)]
    · rw [hregs' r' h71 h74]; simp [t5, t4, t3, t2, t1, Function.update_of_ne h71,
        Function.update_of_ne h74]
    · rw [hrregs' r' h5 h30]; simp [t5, t4, t3, t2, t1, Function.update_of_ne h5,
        Function.update_of_ne h30]
    · simp only [Expr.size] at hc' ⊢
      omega

/-- The input of the masking program. -/
structure MIn (mo WS PR CAP f : ℕ) (pair : Fin mo → Fin m) (c : Fin mo → ℝ) (st : State) :
    Prop where
  r70 : st.regs 70 = f
  r21 : st.regs 21 = mo
  r22 : st.regs 22 = WS
  r73 : st.regs 73 = PR
  r75 : st.regs 75 = CAP
  prs : ∀ k (h : k < mo), st.mem (PR + k) = (pair ⟨k, h⟩ : ℕ)
  caps : ∀ k (h : k < mo), st.rmem (CAP + k) = c ⟨k, h⟩

theorem mask_run (hw : 1 ≤ w) {ω : ℕ → Bool} {WS PR CAP f : ℕ}
    (hWS : WS + mo < 2 ^ w) (hPR : PR + mo < 2 ^ w) (hCAP : CAP + mo ≤ WS) {st : State}
    (hin : MIn mo WS PR CAP f pair c st) :
    ∃ st' cst, Run w p maskProg st ω st' cst ∧ MInv mo WS PR CAP f pair c mo st' ∧
      st'.pos = st.pos ∧ st'.mem = st.mem ∧
      (∀ x, x < WS ∨ WS + mo ≤ x → st'.rmem x = st.rmem x) ∧
      (∀ r', r' ≠ 71 → r' ≠ 74 → st'.regs r' = st.regs r') ∧
      (∀ r', r' ≠ 5 → r' ≠ 30 → st'.rregs r' = st.rregs r') ∧
      cst ≤ 40 * mo + 10 := by
  have h1 := pow_pos_one hw
  set s1 : State := { st with regs := Function.update st.regs 71 0 } with hs1
  set s2 : State := { s1 with rregs := Function.update s1.rregs 5 0 } with hs2
  have q1 : Run w p (.assign 71 (.const 0)) st ω s1 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 71) (ω := ω) (st := st)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have q2 : Run w p (.rassign 5 .zero) s1 ω s2 2 := by
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 5) (ω := ω) (st := s1)
      (e := .zero) (v := 0) (by simp [RExpr.eval])
  have hI : MInv mo WS PR CAP f pair c 0 s2 :=
    ⟨by simp [s2, s1, hin.r70], by simp [s2, s1], by simp [s2, s1, hin.r21],
      by simp [s2, s1, hin.r22], by simp [s2, s1, hin.r73], by simp [s2, s1, hin.r75],
      by simp [s2], fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k hk => by simpa [s2, s1] using hin.prs k hk,
      fun k hk => by simpa [s2, s1] using hin.caps k hk⟩
  obtain ⟨st', c', hr', hI', hpos', hmem', hrm', hregs', hrregs', hc'⟩ :=
    mask_loop (p := p) (ω := ω) hw hWS hPR hCAP mo 0 s2 hI (by omega)
  refine ⟨st', _, q1.seq (q2.seq hr'), hI', by rw [hpos'], by rw [hmem'], fun y hy => ?_,
    fun r' h71 h74 => ?_, fun r' h5 h30 => ?_, by omega⟩
  · rw [hrm' y (by omega)]
  · rw [hregs' r' h71 h74]; simp [s2, s1, Function.update_of_ne h71]
  · rw [hrregs' r' h5 h30]; simp [s2, s1, Function.update_of_ne h5]

/-- One pair `f` (register `70`): mask, select, record the selection at word memory `RO + f`
(`RO` in register `76`). -/
def repBody : Stmt :=
  .seq maskProg (.seq selProg (.seq (.store (.bin .add (.reg 76) (.reg 70)) (.reg 25))
    (.assign 70 (.bin .add (.reg 70) (.const 1)))))

/-- The loop over the `m` pairs (`m` in register `77`). -/
def repLoop : Stmt := .loop (.bin .lt (.reg 70) (.reg 77)) repBody

/-- **The representatives of all pairs on the machine.** -/
def repProg : Stmt := .seq (.assign 70 (.const 0)) repLoop

/-- The input of the representatives program (all but the loop counter). -/
structure RIn (m mo WS PR CAP RO : ℕ) (pair : Fin mo → Fin m) (c : Fin mo → ℝ) (st : State) :
    Prop where
  r77 : st.regs 77 = m
  r76 : st.regs 76 = RO
  r21 : st.regs 21 = mo
  r22 : st.regs 22 = WS
  r73 : st.regs 73 = PR
  r75 : st.regs 75 = CAP
  prs : ∀ k (h : k < mo), st.mem (PR + k) = (pair ⟨k, h⟩ : ℕ)
  caps : ∀ k (h : k < mo), st.rmem (CAP + k) = c ⟨k, h⟩

/-- Registers the representatives program leaves unchanged. -/
def RF (r : ℕ) : Prop := r ≠ 70 ∧ r ≠ 71 ∧ r ≠ 74 ∧ ¬ ForestProgram.selW r

lemma drop_finRange_succ {i : ℕ} (hi : i < m) :
    (List.finRange m).drop i = ⟨i, hi⟩ :: (List.finRange m).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  simp

theorem rep_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {WS PR CAP RO : ℕ} (a0 : Fin mo)
    (hc : ∀ a, 0 < c a) (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hRO : RO + m < 2 ^ w)
    (hCAP : CAP + mo ≤ WS) :
    ∀ (r i : ℕ) (st : State) (L : List (Fin mo)) (n : ℕ),
      RIn m mo WS PR CAP RO pair c st → st.regs 70 = i → i + r = m →
      seqR (((List.finRange m).drop i).map (repOneR (pair := pair) (c := c) a0))
        (shift st.pos ω) = some (L, n) →
      ∃ st' cst, Run w p repLoop st ω st' cst ∧ L.length = r ∧
        (∀ k < r, decO a0 (dec (st'.mem (RO + (i + k)))) = L.getD k a0) ∧
        (∀ x, x < RO + i → st'.mem x = st.mem x) ∧ st'.pos = st.pos + n ∧
        (∀ r', RF r' → st'.regs r' = st.regs r') ∧
        cst ≤ 33 * n + (100 * mo + 120) * r + 4
  | 0, i, st, L, n, hI, h70, hr, h => by
    have h1 := pow_pos_one hw
    obtain rfl : i = m := by omega
    rw [List.drop_eq_nil_of_le (by simp), List.map_nil] at h
    simp only [seqR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hg : (Expr.bin .lt (.reg 70) (.reg 77)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, h70, hI.r77]
    exact ⟨st, _, Run.loop_exit hg, rfl, fun k hk => absurd hk (by omega), fun _ _ => rfl,
      by simp, fun _ _ => rfl, by simp [Expr.size]⟩
  | r + 1, i, st, L, n, hI, h70, hr, h => by
    have h1 := pow_pos_one hw
    have him : i < m := by omega
    have hg : (Expr.bin .lt (.reg 70) (.reg 77)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h70, hI.r77, him, h1]
    rw [drop_finRange_succ him, List.map_cons, seqR] at h
    obtain ⟨a, n1, n2, ha, hm2, rfl⟩ := bind_eq_some.1 h
    obtain ⟨l', hl', rfl⟩ := map_eq_some.1 hm2
    obtain ⟨o, ho, rfl⟩ := map_eq_some.1 ha
    -- masking
    obtain ⟨x1, c1, q1, hM1, hpos1, hmem1, hrm1, hregs1, hrregs1, hc1⟩ :=
      mask_run (p := p) (ω := ω) (f := i) hw (by omega) (by omega) hCAP
        ⟨h70, hI.r21, hI.r22, hI.r73, hI.r75, hI.prs, hI.caps⟩
    -- selection
    have hv := valid_wsF (pair := pair) hc ⟨i, him⟩
    have hin1 : ForestProgram.SelIn mo WS (wsF pair c ⟨i, him⟩) (pcap pair c ⟨i, him⟩) x1 := by
      refine ⟨hM1.r21, hM1.r22, ?_, by simp [wsF], fun k hk => ?_⟩
      · rw [hM1.rr5]; exact sum_wv ⟨i, him⟩
      · rw [hM1.done k hk]; exact (wt_wsF_eq_wv ⟨i, him⟩ k).symm
    obtain ⟨x2, c2, q2, hout2, hpos2, hc2, hf2⟩ :=
      selProg_run (p := p) (ω := ω) (by omega) hWS hv hin1 (by rw [hpos1]; exact ho)
    have h25 := regs25_of_outSel hout2
    have hx2r : ∀ r', ¬ selW r' → x2.regs r' = x1.regs r' := fun r' h' => hf2.regs r' h'
    have h70' : x2.regs 70 = i := by
      rw [hx2r 70 (by simp [selW]), hregs1 70 (by omega) (by omega), h70]
    have h76' : x2.regs 76 = RO := by
      rw [hx2r 76 (by simp [selW]), hregs1 76 (by omega) (by omega), hI.r76]
    have hRi : RO + i < 2 ^ w := by omega
    set x3 : State := { x2 with mem := Function.update x2.mem (RO + i) (enc o)
                                touched := x2.touch (RO + i) } with hx3
    set x4 : State := { x3 with regs := Function.update x3.regs 70 (i + 1) } with hx4
    have q3 : Run w p (.store (.bin .add (.reg 76) (.reg 70)) (.reg 25)) x2 ω x3 5 := by
      simpa [Expr.size] using Run.store (w := w) (p := p) (ω := ω) (st := x2)
        (a := .bin .add (.reg 76) (.reg 70)) (e := .reg 25) (x := RO + i) (v := enc o)
        (by simp [Expr.eval, BinOp.eval, h70', h76', hRi]) (by simp [Expr.eval, h25])
    have q4 : Run w p (.assign 70 (.bin .add (.reg 70) (.const 1))) x3 ω x4 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 70) (ω := ω) (st := x3)
        (e := .bin .add (.reg 70) (.const 1)) (v := i + 1)
        (by simp [Expr.eval, BinOp.eval, x3, h70', h1, show i + 1 < 2 ^ w by omega])
    have hx2m : x2.mem = st.mem := by rw [hf2.mem, hmem1]
    have hreg4 : ∀ r', r' ≠ 70 → r' ≠ 71 → r' ≠ 74 → ¬ selW r' → x4.regs r' = st.regs r' :=
      fun r' h70r h71 h74 hs => by
        simp only [x4, x3, Function.update_of_ne h70r]
        rw [hx2r r' hs, hregs1 r' h71 h74]
    have hI4 : RIn m mo WS PR CAP RO pair c x4 := by
      refine ⟨(hreg4 77 (by omega) (by omega) (by omega) (by simp [selW])).trans hI.r77,
        (hreg4 76 (by omega) (by omega) (by omega) (by simp [selW])).trans hI.r76,
        (hreg4 21 (by omega) (by omega) (by omega) (by simp [selW])).trans hI.r21,
        (hreg4 22 (by omega) (by omega) (by omega) (by simp [selW])).trans hI.r22,
        (hreg4 73 (by omega) (by omega) (by omega) (by simp [selW])).trans hI.r73,
        (hreg4 75 (by omega) (by omega) (by omega) (by simp [selW])).trans hI.r75,
        fun k hk => ?_, fun k hk => ?_⟩
      · simp only [x4, x3]
        rw [Function.update_of_ne (by omega), hx2m]
        exact hI.prs k hk
      · simp only [x4, x3]
        rw [hf2.rmem]
        exact hM1.caps k hk
    have hpos4 : x4.pos = st.pos + n1 := by
      show x2.pos = st.pos + n1
      rw [hpos2, hpos1]
    obtain ⟨st', c', hr', hlen', hmem', hlow', hpos', hrf', hc'⟩ :=
      rep_loop hw a0 hc hWS hPR hRO hCAP r (i + 1) x4 l' n2 hI4 (by simp [x4]) (by omega)
        (by rw [hpos4, ← shift_shift]; exact hl')
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq (q2.seq (q3.seq q4))) hr',
      by simp [hlen'], fun k hk => ?_, fun y hy => ?_, by rw [hpos', hpos4]; ring,
      fun r' hr'' => by rw [hrf' r' hr'', hreg4 r' hr''.1 hr''.2.1 hr''.2.2.1 hr''.2.2.2], ?_⟩
    · rcases k with _ | k
      · rw [add_zero, hlow' _ (by omega)]
        simp [x4, x3, dec_enc]
      · have := hmem' k (by omega)
        rw [show RO + (i + (k + 1)) = RO + (i + 1 + k) by ring, this]
        simp
    · rw [hlow' _ (by omega)]
      simp [x4, x3, Function.update_of_ne (show y ≠ RO + i by omega), hx2m]
    · have hmul : (100 * mo + 120) * (r + 1) = (100 * mo + 120) * r + (100 * mo + 120) := by
        ring
      simp only [Expr.size] at hc' ⊢
      omega

/-- The representatives read from the final memory. -/
def outR (a0 : Fin mo) (m RO : ℕ) (st : State) : Fin m → Fin mo :=
  fun f => decO a0 (dec (st.mem (RO + f)))

/-- **`repProg` refines the representatives reader**, for every bit budget. -/
theorem rep_refines (hw : 1 ≤ w) {WS PR CAP RO : ℕ} (a0 : Fin mo) (hc : ∀ a, 0 < c a)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hRO : RO + m < 2 ^ w)
    (hCAP : CAP + mo ≤ WS) {st : State} (hin : RIn m mo WS PR CAP RO pair c st) (N : ℕ) :
    Refines w p repProg st (repsR (pair := pair) (c := c) a0) (outR a0 m RO) N 33
      ((100 * mo + 120) * m + 8) := by
  intro ω r n h _
  have h1 := pow_pos_one hw
  obtain ⟨L, hL, rfl⟩ := map_eq_some.1 h
  set s1 : State := { st with regs := Function.update st.regs 70 0 } with hs1
  have q1 : Run w p (.assign 70 (.const 0)) st ω s1 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 70) (ω := ω) (st := st)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have hin1 : RIn m mo WS PR CAP RO pair c s1 :=
    ⟨by simp [s1, hin.r77], by simp [s1, hin.r76], by simp [s1, hin.r21], by simp [s1, hin.r22],
      by simp [s1, hin.r73], by simp [s1, hin.r75], fun k hk => by simpa [s1] using hin.prs k hk,
      fun k hk => by simpa [s1] using hin.caps k hk⟩
  obtain ⟨st', c', hr', hlen', hmem', -, -, -, hc'⟩ :=
    rep_loop (p := p) (ω := ω) hw a0 hc hWS hPR hRO hCAP m 0 s1 L n hin1 (by simp [s1])
      (by omega) (by simpa [s1] using hL)
  refine ⟨st', _, q1.seq hr', ?_, by omega⟩
  funext f
  rw [outR, show RO + (f : ℕ) = RO + (0 + f) by ring, hmem' f f.isLt]
  rfl

/-- **Exact law of the machine's representatives**: `repProg` ends with representatives of all
pairs distributed exactly as `repLaw` (independent, proportional to capacity). -/
theorem repProg_law (hw : 1 ≤ w) {WS PR CAP RO : ℕ} (a0 : Fin mo) (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair) (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO)
    (hRO : RO + m < 2 ^ w) (hCAP : CAP + mo ≤ WS) {st : State}
    (hin : RIn m mo WS PR CAP RO pair c st) (r : Fin m → Fin mo) :
    coins (ProgOut w p repProg st (outR a0 m RO) r) = repLaw hc hsurj r :=
  law_exact (hasLaw_repsR hc hsurj a0) (EBits_repsR hc hsurj a0)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)))
    (fun N => rep_refines hw a0 hc hWS hPR hRO hCAP hin N) r

/-- **One run of `repProg`**, with position, memory and register frames. -/
theorem rep_run (hw : 1 ≤ w) {ω : ℕ → Bool} {WS PR CAP RO : ℕ} (a0 : Fin mo) (hc : ∀ a, 0 < c a)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hRO : RO + m < 2 ^ w)
    (hCAP : CAP + mo ≤ WS) {st : State} (hin : RIn m mo WS PR CAP RO pair c st)
    {r : Fin m → Fin mo} {n : ℕ}
    (h : repsR (pair := pair) (c := c) a0 (shift st.pos ω) = some (r, n)) :
    ∃ st' cst, Run w p repProg st ω st' cst ∧ outR a0 m RO st' = r ∧ st'.pos = st.pos + n ∧
      (∀ x, x < RO → st'.mem x = st.mem x) ∧ (∀ r', RF r' → st'.regs r' = st.regs r') ∧
      cst ≤ 33 * n + ((100 * mo + 120) * m + 8) := by
  have h1 := pow_pos_one hw
  obtain ⟨L, hL, rfl⟩ := map_eq_some.1 h
  set s1 : State := { st with regs := Function.update st.regs 70 0 } with hs1
  have q1 : Run w p (.assign 70 (.const 0)) st ω s1 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 70) (ω := ω) (st := st)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have hin1 : RIn m mo WS PR CAP RO pair c s1 :=
    ⟨by simp [s1, hin.r77], by simp [s1, hin.r76], by simp [s1, hin.r21], by simp [s1, hin.r22],
      by simp [s1, hin.r73], by simp [s1, hin.r75], fun k hk => by simpa [s1] using hin.prs k hk,
      fun k hk => by simpa [s1] using hin.caps k hk⟩
  obtain ⟨st', c', hr', hlen', hmem', hlow', hpos', hrf', hc'⟩ :=
    rep_loop (p := p) (ω := ω) hw a0 hc hWS hPR hRO hCAP m 0 s1 L n hin1 (by simp [s1])
      (by omega) (by simpa [s1] using hL)
  refine ⟨st', _, q1.seq hr', ?_, by rw [hpos'], fun x hx => by rw [hlow' x (by omega)],
    fun r' hr'' => by rw [hrf' r' hr'']; simp [s1, Function.update_of_ne hr''.1], by omega⟩
  funext f
  rw [outR, show RO + (f : ℕ) = RO + (0 + f) by ring, hmem' f f.isLt]
  rfl

/-! ### Machine level: the returned tree -/

/-- The decoded representative of a recorded word, as a number. -/
def dR (a0 mo x : ℕ) : ℕ := if x = 0 then a0 else if x - 1 < mo then x - 1 else a0

lemma dR_eq (a0 : Fin mo) (x : ℕ) : dR a0 mo x = (decO a0 (dec x) : ℕ) := by
  unfold dR dec decO
  by_cases h0 : x = 0
  · simp [h0]
  · by_cases h1 : x - 1 < mo <;> simp [h0, h1]

/-- Clear the output flags `TR, …, TR + mo − 1` (`TR` in register `82`, counter `81`). -/
def clearBody : Stmt :=
  .seq (.store (.bin .add (.reg 82) (.reg 81)) (.const 0))
    (.assign 81 (.bin .add (.reg 81) (.const 1)))

def clearLoop : Stmt := .loop (.bin .lt (.reg 81) (.reg 21)) clearBody

/-- Record pair `f` (register `83`) of the selected forest: decode its representative word at
`RO + f` and set its output flag. -/
def writeSt (mo a0 : ℕ) : Stmt :=
  .seq (.assign 87 (.load (.bin .add (.reg 76) (.reg 83))))
  (.seq (.cond (.reg 87)
      (.cond (.bin .lt (.reg 87) (.const (mo + 1)))
        (.assign 88 (.bin .sub (.reg 87) (.const 1))) (.assign 88 (.const a0)))
      (.assign 88 (.const a0)))
    (.store (.bin .add (.reg 82) (.reg 88)) (.const 1)))

/-- One pair: if its flag in the selected forest (word memory `base + f`, `base` in register `85`)
is `1`, record it. -/
def outBody (mo a0 : ℕ) : Stmt :=
  .seq (.assign 84 (.load (.bin .add (.reg 85) (.reg 83))))
  (.seq (.cond (.bin .eq (.reg 84) (.const 1)) (writeSt mo a0) .nop)
    (.assign 83 (.bin .add (.reg 83) (.const 1))))

def outLoop (mo a0 : ℕ) : Stmt := .loop (.bin .lt (.reg 83) (.reg 77)) (outBody mo a0)

/-- **The returned tree.** Clear the output flags, compute the base address `A + idx·m` of the
selected forest's flags (`A` in register `86`, the index in register `60`), record the
representatives of its pairs. -/
def outProg (mo a0 : ℕ) : Stmt :=
  .seq (.assign 81 (.const 0)) (.seq clearLoop
    (.seq (.assign 85 (.bin .add (.reg 86) (.bin .mul (.reg 60) (.reg 77))))
      (.seq (.assign 83 (.const 0)) (outLoop mo a0))))

structure CInv (mo TR : ℕ) (M0 : ℕ → ℕ) (i : ℕ) (st : State) : Prop where
  r81 : st.regs 81 = i
  r21 : st.regs 21 = mo
  r82 : st.regs 82 = TR
  zero : ∀ k < i, st.mem (TR + k) = 0
  other : ∀ x, ¬ (TR ≤ x ∧ x < TR + i) → st.mem x = M0 x

theorem clear_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {TR : ℕ} {M0 : ℕ → ℕ} (hTR : TR + mo < 2 ^ w) :
    ∀ (r i : ℕ) (st : State), CInv mo TR M0 i st → i + r = mo →
      ∃ st' cst, Run w p clearLoop st ω st' cst ∧ CInv mo TR M0 mo st' ∧ st'.pos = st.pos ∧
        (∀ r', r' ≠ 81 → st'.regs r' = st.regs r') ∧ cst ≤ 20 * r + 4
  | 0, i, st, hI, hr => by
    obtain rfl : i = mo := by omega
    have hg : (Expr.bin .lt (.reg 81) (.reg 21)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, hI.r81, hI.r21]
    exact ⟨st, _, Run.loop_exit hg, hI, rfl, fun _ _ => rfl, by simp [Expr.size]⟩
  | r + 1, i, st, hI, hr => by
    have h1 := pow_pos_one hw
    have him : i < mo := by omega
    have hg : (Expr.bin .lt (.reg 81) (.reg 21)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, hI.r81, hI.r21, him, h1]
    set t1 : State := { st with mem := Function.update st.mem (TR + i) 0
                                touched := st.touch (TR + i) } with ht1
    set t2 : State := { t1 with regs := Function.update t1.regs 81 (i + 1) } with ht2
    have q1 : Run w p (.store (.bin .add (.reg 82) (.reg 81)) (.const 0)) st ω t1 5 := by
      simpa [Expr.size] using Run.store (w := w) (p := p) (ω := ω) (st := st)
        (a := .bin .add (.reg 82) (.reg 81)) (e := .const 0) (x := TR + i) (v := 0)
        (by simp [Expr.eval, BinOp.eval, hI.r82, hI.r81, show TR + i < 2 ^ w by omega])
        (by simp [Expr.eval])
    have q2 : Run w p (.assign 81 (.bin .add (.reg 81) (.const 1))) t1 ω t2 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 81) (ω := ω) (st := t1)
        (e := .bin .add (.reg 81) (.const 1)) (v := i + 1)
        (by simp [Expr.eval, BinOp.eval, t1, hI.r81, h1, show i + 1 < 2 ^ w by omega])
    have hI2 : CInv mo TR M0 (i + 1) t2 := by
      refine ⟨by simp [t2], by simp [t2, t1, hI.r21], by simp [t2, t1, hI.r82],
        fun k hk => ?_, fun x hx => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · simp only [t2, t1]
          rw [Function.update_of_ne (by omega)]; exact hI.zero k hk
        · simp [t2, t1]
      · simp only [t2, t1]
        rw [Function.update_of_ne (by omega)]
        exact hI.other x (by omega)
    obtain ⟨st', c', hr', hI', hpos', hregs', hc'⟩ :=
      clear_loop hw hTR r (i + 1) t2 hI2 (by omega)
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', hI', by rw [hpos'],
      fun r' h81 => by rw [hregs' r' h81]; simp [t2, t1, Function.update_of_ne h81], ?_⟩
    simp only [Expr.size] at hc' ⊢
    omega

/-- Invariant of the output loop after `f` pairs. -/
structure OInv (m mo TR base RO a0 : ℕ) (M0 : ℕ → ℕ) (f : ℕ) (st : State) : Prop where
  r83 : st.regs 83 = f
  r77 : st.regs 77 = m
  r76 : st.regs 76 = RO
  r21 : st.regs 21 = mo
  r82 : st.regs 82 = TR
  r85 : st.regs 85 = base
  low : ∀ x < TR, st.mem x = M0 x
  out : ∀ a < mo, (st.mem (TR + a) = 1 ↔
    ∃ g < f, M0 (base + g) = 1 ∧ dR a0 mo (M0 (RO + g)) = a)

theorem out_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {TR base RO a0 : ℕ} {M0 : ℕ → ℕ}
    (ha0 : a0 < mo) (hTR : TR + mo < 2 ^ w) (hbase : base + m ≤ TR) (hRO : RO + m ≤ TR) :
    ∀ (r f : ℕ) (st : State), OInv m mo TR base RO a0 M0 f st → f + r = m →
      ∃ st' cst, Run w p (outLoop mo a0) st ω st' cst ∧ OInv m mo TR base RO a0 M0 m st' ∧
        st'.pos = st.pos ∧ cst ≤ 50 * r + 4
  | 0, f, st, hI, hr => by
    obtain rfl : f = m := by omega
    have hg : (Expr.bin .lt (.reg 83) (.reg 77)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, hI.r83, hI.r77]
    exact ⟨st, _, Run.loop_exit hg, hI, rfl, by simp [Expr.size]⟩
  | r + 1, f, st, hI, hr => by
    have h1 := pow_pos_one hw
    have hfm : f < m := by omega
    have hg : (Expr.bin .lt (.reg 83) (.reg 77)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, hI.r83, hI.r77, hfm, h1]
    set fl : ℕ := M0 (base + f) with hfl
    set x : ℕ := M0 (RO + f) with hx
    set y : ℕ := dR a0 mo x with hy
    have hymo : y < mo := by
      simp only [hy, dR]; split_ifs <;> omega
    have hyw : y < 2 ^ w := by omega
    have ha0w : a0 < 2 ^ w := by omega
    have hmo1 : mo + 1 < 2 ^ w := by omega
    set t1 : State := { st with regs := Function.update st.regs 84 fl } with ht1
    have q1 : Run w p (.assign 84 (.load (.bin .add (.reg 85) (.reg 83)))) st ω t1 5 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 84) (ω := ω) (st := st)
        (e := .load (.bin .add (.reg 85) (.reg 83))) (v := fl)
        (by simp [Expr.eval, BinOp.eval, hI.r85, hI.r83, show base + f < 2 ^ w by omega,
          hI.low _ (show base + f < TR by omega), fl])
    -- the state after the conditional
    have hcond : ∃ t2 c2, c2 ≤ 30 ∧
        Run w p (.cond (.bin .eq (.reg 84) (.const 1)) (writeSt mo a0) .nop) t1 ω t2 c2 ∧
        t2.pos = st.pos ∧
        (∀ r', r' ≠ 87 → r' ≠ 88 → t2.regs r' = t1.regs r') ∧
        (∀ y', y' ≠ TR + y → t2.mem y' = st.mem y') ∧
        (fl = 1 → t2.mem (TR + y) = 1) ∧ (fl ≠ 1 → t2.mem (TR + y) = st.mem (TR + y)) := by
      by_cases hf1 : fl = 1
      · -- write branch
        set u1 : State := { t1 with regs := Function.update t1.regs 87 x } with hu1
        set u2 : State := { u1 with regs := Function.update u1.regs 88 y } with hu2
        set u3 : State := { u2 with mem := Function.update u2.mem (TR + y) 1
                                    touched := u2.touch (TR + y) } with hu3
        have w1 : Run w p (.assign 87 (.load (.bin .add (.reg 76) (.reg 83)))) t1 ω u1 5 := by
          simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 87) (ω := ω) (st := t1)
            (e := .load (.bin .add (.reg 76) (.reg 83))) (v := x)
            (by simp [Expr.eval, BinOp.eval, t1, hI.r76, hI.r83, show RO + f < 2 ^ w by omega,
              hI.low _ (show RO + f < TR by omega), x])
        have w2 : ∃ c3, c3 ≤ 12 ∧ Run w p (.cond (.reg 87)
            (.cond (.bin .lt (.reg 87) (.const (mo + 1)))
              (.assign 88 (.bin .sub (.reg 87) (.const 1))) (.assign 88 (.const a0)))
            (.assign 88 (.const a0))) u1 ω u2 c3 := by
          by_cases hx0 : x = 0
          · have hya : y = a0 := by simp [hy, dR, hx0]
            have a := Run.assign (w := w) (p := p) (r := 88) (ω := ω) (st := u1)
              (e := .const a0) (v := y) (by simp [Expr.eval, hya, ha0w])
            refine ⟨_, ?_, Run.cond (v := 0) (by simp [Expr.eval, u1, hx0]) (by simpa using a)⟩
            simp [Expr.size]
          · by_cases hxm : x - 1 < mo
            · have hyx : y = x - 1 := by simp [hy, dR, hx0, hxm]
              have hxl : x < mo + 1 := by omega
              have a := Run.assign (w := w) (p := p) (r := 88) (ω := ω) (st := u1)
                (e := .bin .sub (.reg 87) (.const 1)) (v := y)
                (by simp [Expr.eval, BinOp.eval, u1, h1, ← hyx, hyw])
              have b := Run.cond (w := w) (p := p) (ω := ω) (st := u1) (v := 1)
                (e := .bin .lt (.reg 87) (.const (mo + 1)))
                (s := .assign 88 (.bin .sub (.reg 87) (.const 1))) (t := .assign 88 (.const a0))
                (by simp [Expr.eval, BinOp.eval, u1, hxl, h1, hmo1])
                (by simpa using a)
              refine ⟨_, ?_, Run.cond (v := x) (by simp [Expr.eval, u1]) (by simpa [hx0] using b)⟩
              simp [Expr.size]
            · have hya : y = a0 := by simp [hy, dR, hx0, hxm]
              have hxl : ¬ x < mo + 1 := by omega
              have a := Run.assign (w := w) (p := p) (r := 88) (ω := ω) (st := u1)
                (e := .const a0) (v := y) (by simp [Expr.eval, hya, ha0w])
              have b := Run.cond (w := w) (p := p) (ω := ω) (st := u1) (v := 0)
                (e := .bin .lt (.reg 87) (.const (mo + 1)))
                (s := .assign 88 (.bin .sub (.reg 87) (.const 1))) (t := .assign 88 (.const a0))
                (by simp [Expr.eval, BinOp.eval, u1, hxl, hmo1])
                (by simpa using a)
              refine ⟨_, ?_, Run.cond (v := x) (by simp [Expr.eval, u1]) (by simpa [hx0] using b)⟩
              simp [Expr.size]
        obtain ⟨c3, hc3, w2⟩ := w2
        have w3 : Run w p (.store (.bin .add (.reg 82) (.reg 88)) (.const 1)) u2 ω u3 5 := by
          simpa [Expr.size] using Run.store (w := w) (p := p) (ω := ω) (st := u2)
            (a := .bin .add (.reg 82) (.reg 88)) (e := .const 1) (x := TR + y) (v := 1)
            (by simp [Expr.eval, BinOp.eval, u2, u1, t1, hI.r82, show TR + y < 2 ^ w by omega])
            (by simp [Expr.eval, h1])
        have wr : Run w p (writeSt mo a0) t1 ω u3 _ := w1.seq (w2.seq w3)
        refine ⟨u3, _, ?_, Run.cond (v := 1) (by simp [Expr.eval, BinOp.eval, t1, hf1, h1])
          (by simpa using wr), by simp [u3, u2, u1, t1], fun r' h87 h88 => ?_, fun y' hy' => ?_,
          fun _ => by simp [u3], fun h => absurd hf1 h⟩
        · simp only [Expr.size] at hc3 ⊢; omega
        · simp [u3, u2, u1, Function.update_of_ne h87, Function.update_of_ne h88]
        · simp [u3, u2, u1, t1, Function.update_of_ne hy']
      · have b := Run.cond (w := w) (p := p) (ω := ω) (st := t1) (v := 0)
          (e := .bin .eq (.reg 84) (.const 1)) (s := writeSt mo a0) (t := .nop)
          (by simp [Expr.eval, BinOp.eval, t1, hf1, h1]) (by simpa using ForestProgram.run_nop)
        exact ⟨t1, _, by simp [Expr.size], b, by simp [t1], fun _ _ _ => rfl,
          fun y' _ => by simp [t1], fun h => absurd h hf1, fun _ => by simp [t1]⟩
    obtain ⟨t2, c2, hc2, q2, hpos2, hregs2, hmem2, hset2, hkeep2⟩ := hcond
    set t3 : State := { t2 with regs := Function.update t2.regs 83 (f + 1) } with ht3
    have h83 : t2.regs 83 = f := by
      rw [hregs2 83 (by omega) (by omega)]; simp [t1, hI.r83]
    have q3 : Run w p (.assign 83 (.bin .add (.reg 83) (.const 1))) t2 ω t3 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 83) (ω := ω) (st := t2)
        (e := .bin .add (.reg 83) (.const 1)) (v := f + 1)
        (by simp [Expr.eval, BinOp.eval, h83, h1, show f + 1 < 2 ^ w by omega])
    have hreg3 : ∀ r', r' ≠ 83 → r' ≠ 84 → r' ≠ 87 → r' ≠ 88 → t3.regs r' = st.regs r' :=
      fun r' h83' h84 h87 h88 => by
        simp only [t3, Function.update_of_ne h83']
        rw [hregs2 r' h87 h88]; simp [t1, Function.update_of_ne h84]
    have hI3 : OInv m mo TR base RO a0 M0 (f + 1) t3 := by
      refine ⟨by simp [t3], (hreg3 77 (by omega) (by omega) (by omega) (by omega)).trans hI.r77,
        (hreg3 76 (by omega) (by omega) (by omega) (by omega)).trans hI.r76,
        (hreg3 21 (by omega) (by omega) (by omega) (by omega)).trans hI.r21,
        (hreg3 82 (by omega) (by omega) (by omega) (by omega)).trans hI.r82,
        (hreg3 85 (by omega) (by omega) (by omega) (by omega)).trans hI.r85,
        fun x' hx' => ?_, fun a ha => ?_⟩
      · show t2.mem x' = M0 x'
        rw [hmem2 x' (by omega)]; exact hI.low x' hx'
      · show t2.mem (TR + a) = 1 ↔ _
        by_cases hay : a = y
        · subst hay
          by_cases hf1 : fl = 1
          · rw [hset2 hf1]
            exact ⟨fun _ => ⟨f, by omega, hf1, rfl⟩, fun _ => rfl⟩
          · rw [hkeep2 hf1, hI.out _ ha]
            constructor
            · rintro ⟨g, hg, h1', h2'⟩; exact ⟨g, by omega, h1', h2'⟩
            · rintro ⟨g, hg, h1', h2'⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | rfl
              · exact ⟨g, hg, h1', h2'⟩
              · exact absurd h1' hf1
        · rw [hmem2 _ (by omega), hI.out _ ha]
          constructor
          · rintro ⟨g, hg, h1', h2'⟩; exact ⟨g, by omega, h1', h2'⟩
          · rintro ⟨g, hg, h1', h2'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | rfl
            · exact ⟨g, hg, h1', h2'⟩
            · exact absurd h2'.symm hay
    obtain ⟨st', c', hr', hI', hpos', hc'⟩ :=
      out_loop hw ha0 hTR hbase hRO r (f + 1) t3 hI3 (by omega)
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq (q2.seq q3)) hr', hI', ?_, ?_⟩
    · rw [hpos']; simp [t3, hpos2]
    · simp only [Expr.size] at hc' ⊢; omega

/-- The input of the output program. -/
structure OIn (m mo TR A RO idx : ℕ) (st : State) : Prop where
  r77 : st.regs 77 = m
  r76 : st.regs 76 = RO
  r21 : st.regs 21 = mo
  r82 : st.regs 82 = TR
  r86 : st.regs 86 = A
  r60 : st.regs 60 = idx

/-- The returned tree read from the output flags. -/
def outTree (mo TR : ℕ) (st : State) : Finset (Fin mo) :=
  Finset.univ.filter fun a : Fin mo => st.mem (TR + a) = 1

theorem out_run (hw : 1 ≤ w) {ω : ℕ → Bool} {TR A RO idx : ℕ} (a0 : Fin mo)
    (hTR : TR + mo < 2 ^ w) (hbase : A + idx * m + m ≤ TR) (hRO : RO + m ≤ TR) {st : State}
    (hin : OIn m mo TR A RO idx st) :
    ∃ st' cst, Run w p (outProg mo a0) st ω st' cst ∧ st'.pos = st.pos ∧
      outTree mo TR st' = (Finset.univ.filter (fun g : Fin m => st.mem (A + idx * m + g) = 1)).image
        (fun g : Fin m => decO a0 (dec (st.mem (RO + g)))) ∧
      cst ≤ 20 * mo + 50 * m + 30 := by
  have h1 := pow_pos_one hw
  set s1 : State := { st with regs := Function.update st.regs 81 0 } with hs1
  have q1 : Run w p (.assign 81 (.const 0)) st ω s1 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 81) (ω := ω) (st := st)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have hC : CInv mo TR st.mem 0 s1 :=
    ⟨by simp [s1], by simp [s1, hin.r21], by simp [s1, hin.r82], fun k hk => absurd hk (by omega),
      fun x _ => by simp [s1]⟩
  obtain ⟨s2, c2, q2, hC2, hpos2, hregs2, hc2⟩ :=
    clear_loop (p := p) (ω := ω) hw hTR mo 0 s1 hC (by omega)
  have hr2 : ∀ r', r' ≠ 81 → s2.regs r' = st.regs r' := fun r' h => by
    rw [hregs2 r' h]; simp [s1, Function.update_of_ne h]
  set base := A + idx * m with hbase'
  set s3 : State := { s2 with regs := Function.update s2.regs 85 base } with hs3
  have q3 : Run w p (.assign 85 (.bin .add (.reg 86) (.bin .mul (.reg 60) (.reg 77)))) s2 ω s3 6 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 85) (ω := ω) (st := s2)
      (e := .bin .add (.reg 86) (.bin .mul (.reg 60) (.reg 77))) (v := base)
      (by simp [Expr.eval, BinOp.eval, hr2 86 (by omega), hr2 60 (by omega),
        hr2 77 (by omega), hin.r86, hin.r60, hin.r77, base,
        show idx * m < 2 ^ w by omega, show A + idx * m < 2 ^ w by omega])
  set s4 : State := { s3 with regs := Function.update s3.regs 83 0 } with hs4
  have q4 : Run w p (.assign 83 (.const 0)) s3 ω s4 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 83) (ω := ω) (st := s3)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have hO : OInv m mo TR base RO a0 st.mem 0 s4 := by
    refine ⟨by simp [s4], ?_, ?_, ?_, ?_, by simp [s4, s3], fun x hx => ?_, fun a ha => ?_⟩
    · simp [s4, s3]; rw [hr2 77 (by omega), hin.r77]
    · simp [s4, s3]; rw [hr2 76 (by omega), hin.r76]
    · simp [s4, s3]; rw [hr2 21 (by omega), hin.r21]
    · simp [s4, s3]; rw [hr2 82 (by omega), hin.r82]
    · simp only [s4, s3]; exact hC2.other x (by omega)
    · simp only [s4, s3]
      rw [hC2.zero a ha]
      simp
  obtain ⟨s5, c5, q5, hO5, hpos5, hc5⟩ :=
    out_loop (p := p) (ω := ω) (a0 := (a0 : ℕ)) hw a0.isLt hTR hbase hRO m 0 s4 hO (by omega)
  refine ⟨s5, _, q1.seq (q2.seq (q3.seq (q4.seq q5))), ?_, ?_, ?_⟩
  · rw [hpos5]; simp [s4, s3, hpos2, s1]
  · ext a
    simp only [outTree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [hO5.out a a.isLt]
    constructor
    · rintro ⟨g, hg, h1', h2'⟩
      refine ⟨⟨g, hg⟩, h1', Fin.ext ?_⟩
      rw [← dR_eq a0]; exact h2'
    · rintro ⟨g, h1', rfl⟩
      exact ⟨g, g.isLt, h1', dR_eq a0 _⟩
  · omega

/-! ### Machine level: the whole tail -/

/-- **The tail of §6 on the machine**: the uniform index, the representatives of all pairs, the
returned tree. -/
def tailProg (mo a0 : ℕ) : Stmt := .seq Section10.LevelProgram.uniProg (.seq repProg (outProg mo a0))

/-- The input of `tailProg`, for a forest state `s` whose flags lie at `A + j m + g`. -/
structure TIn (m mo WS PR CAP RO TR A k B : ℕ) (pair : Fin mo → Fin m) (c : Fin mo → ℝ)
    (s : PState (Fin m)) (st : State) : Prop where
  rin : RIn m mo WS PR CAP RO pair c st
  r64 : st.regs 64 = k
  r65 : st.regs 65 = B
  r82 : st.regs 82 = TR
  r86 : st.regs 86 = A
  flags : ∀ j < k, ∀ g : Fin m, st.mem (A + j * m + g) = 1 ↔ g ∈ s.acc j

/-- **`tailProg` refines the tail reader** (for `0 < k`), for every bit budget. -/
theorem tail_refines (hw : 1 ≤ w) {WS PR CAP RO TR A k B : ℕ} (a0 : Fin mo) (hc : ∀ a, 0 < c a)
    (hk : 0 < k) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A + k * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w)
    {s : PState (Fin m)} {st : State} (hin : TIn m mo WS PR CAP RO TR A k B pair c s st) (N : ℕ) :
    Refines w p (tailProg mo a0) st (tailTreeR (pair := pair) (c := c) s k B a0) (outTree mo TR) N
      40 ((100 * mo + 120) * m + 20 * mo + 50 * m + 50) := by
  intro ω T n h _
  unfold tailTreeR idxR at h
  simp only [hk, ↓reduceIte] at h
  obtain ⟨j, n1, n2, hj, hm2, rfl⟩ := bind_eq_some.1 h
  obtain ⟨r, hr, rfl⟩ := map_eq_some.1 hm2
  -- the index
  obtain ⟨st1, c1, q1, h60, hpos1, hc1, hf1⟩ :=
    Section10.LevelProgram.uni_run (p := p) (ω := ω) hw hBw hB1 hin.r64 hin.r65 hj
  have hjk : j < k := Section10.LevelProgram.uniformU_lt hj
  have hreg1 : ∀ r', ¬ (60 ≤ r' ∧ r' ≤ 63) → st1.regs r' = st.regs r' := fun r' h' =>
    hf1.regs r' h'
  have hin1 : RIn m mo WS PR CAP RO pair c st1 := by
    have hR := hin.rin
    refine ⟨(hreg1 77 (by omega)).trans hR.r77, (hreg1 76 (by omega)).trans hR.r76,
      (hreg1 21 (by omega)).trans hR.r21, (hreg1 22 (by omega)).trans hR.r22,
      (hreg1 73 (by omega)).trans hR.r73, (hreg1 75 (by omega)).trans hR.r75,
      fun k' hk' => by rw [hf1.mem]; exact hR.prs k' hk', fun k' hk' => by
        rw [hf1.rmem]; exact hR.caps k' hk'⟩
  -- the representatives
  obtain ⟨st2, c2, q2, hout2, hpos2, hlow2, hrf2, hc2⟩ :=
    rep_run (p := p) (ω := ω) hw a0 hc hWS hPR (by omega) hCAP hin1
      (by rw [hpos1, ← shift_shift]; exact hr)
  have hreg2 : ∀ r', RF r' → ¬ (60 ≤ r' ∧ r' ≤ 63) → st2.regs r' = st.regs r' :=
    fun r' h1' h2' => (hrf2 r' h1').trans (hreg1 r' h2')
  have hRF : ∀ r', r' ≠ 70 → r' ≠ 71 → r' ≠ 74 → 26 < r' → RF r' := fun r' a b c' d =>
    ⟨a, b, c', by simp only [ForestProgram.selW]; omega⟩
  have hin2 : OIn m mo TR A RO j st2 := by
    have hR := hin.rin
    refine ⟨(hreg2 77 (hRF 77 (by omega) (by omega) (by omega) (by omega)) (by omega)).trans hR.r77,
      (hreg2 76 (hRF 76 (by omega) (by omega) (by omega) (by omega)) (by omega)).trans hR.r76,
      (hreg2 21 ⟨by omega, by omega, by omega, by simp [ForestProgram.selW]⟩ (by omega)).trans
        hR.r21,
      (hreg2 82 (hRF 82 (by omega) (by omega) (by omega) (by omega)) (by omega)).trans hin.r82,
      (hreg2 86 (hRF 86 (by omega) (by omega) (by omega) (by omega)) (by omega)).trans hin.r86,
      (hrf2 60 (hRF 60 (by omega) (by omega) (by omega) (by omega))).trans h60⟩
  -- the tree
  have hjkm : j * m + m ≤ k * m := by
    have := Nat.mul_le_mul_right m (show j + 1 ≤ k by omega); rw [add_mul, one_mul] at this
    exact this
  have hjm : A + j * m + m ≤ TR := by omega
  obtain ⟨st3, c3, q3, -, hout3, hc3⟩ :=
    out_run (p := p) (ω := ω) hw a0 hTR hjm hRO hin2
  refine ⟨st3, _, q1.seq (q2.seq q3), ?_, ?_⟩
  · rw [hout3]
    have hfl : (Finset.univ.filter fun g : Fin m => st2.mem (A + j * m + g) = 1) = s.acc j := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : A + j * m + g < RO := by have := g.isLt; generalize j * m = Y at hjkm ⊢; omega
      rw [hlow2 _ hlt, hf1.mem]
      exact hin.flags j hjk g
    rw [hfl, ← hout2]
    rfl
  · generalize (100 * mo + 120) * m = X at hc2 ⊢
    omega

/-- **Exact law of the machine's returned tree** (for `0 < k`): `tailProg` returns a tree
distributed exactly as `tree` under `tail` with prefix length `k` (`tailTreePMF`), i.e. as the
§6.4 output given the forest state. -/
theorem tailProg_law (hw : 1 ≤ w) {WS PR CAP RO TR A k B : ℕ} (a0 : Fin mo) (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair) (hk : 0 < k) (hkB : k ≤ 2 ^ B) (hB1 : 1 ≤ B)
    (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A + k * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w)
    {s : PState (Fin m)} {st : State} (hin : TIn m mo WS PR CAP RO TR A k B pair c s st)
    (T : Finset (Fin mo)) :
    coins (ProgOut w p (tailProg mo a0) st (outTree mo TR) T) = tailTreePMF hc hsurj s k T := by
  have hlaw := hasLaw_tailTreeR (pair := pair) (c := c) hc hsurj s hkB a0
  have hidx : (idxR k B).HasLaw (idxLaw k) := hasLaw_idxR hkB
  have hdet : ∀ j, (Reader.map (fun r => (s.acc j).image r)
      (repsR (pair := pair) (c := c) a0)).Det :=
    fun j => (hasLaw_map _ (hasLaw_repsR hc hsurj a0)).1
  have hE : EBits (tailTreeR (pair := pair) (c := c) s k B a0) ≤
      B * ((k : ℝ≥0∞) * Section10.LevelProgram.q2 B)⁻¹ + m * (2 * mo) := by
    unfold tailTreeR
    rw [EBits_bind hidx hdet]
    refine add_le_add ?_ ?_
    · unfold idxR; simp only [hk, ↓reduceIte]; exact Section10.LevelProgram.EBits_uniformU hk hkB
    · calc ∑' j, idxLaw k j * EBits (Reader.map (fun r => (s.acc j).image r)
            (repsR (pair := pair) (c := c) a0))
          ≤ ∑' j, idxLaw k j * (m * (2 * mo)) := ENNReal.tsum_le_tsum fun j => by
            gcongr
            rw [EBits_map _ (hasLaw_repsR hc hsurj a0)]
            exact EBits_repsR hc hsurj a0
        _ = m * (2 * mo) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hfin : B * ((k : ℝ≥0∞) * Section10.LevelProgram.q2 B)⁻¹ + m * (2 * mo) ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))⟩
    exact ENNReal.inv_ne_top.2 (mul_ne_zero (by exact_mod_cast hk.ne')
      (Section10.LevelProgram.q2_ne_zero B))
  exact law_exact hlaw hE hfin
    (fun N => tail_refines hw a0 hc hk hB1 hBw hWS hPR hCAP hA hRO hTR hin N) T

/-- **Bridge from `baseProg`**: a memory encoding (`EncU`) a forest state `s` with `K ≥ k`
forests carries the forest flags `tailProg` reads. -/
lemma flags_of_encU {n : ℕ} {G : Graph.Multigraph (Fin n) (Fin m)} {K P Z A T k : ℕ}
    {s : PState (Fin m)} {M : ℕ → ℕ} (h : UnionFind.EncU G K P Z A T s M) (hk : k ≤ K) :
    ∀ j < k, ∀ g : Fin m, M (A + j * m + g) = 1 ↔ g ∈ s.acc j :=
  fun j hj g => h.2.2.1 j (by omega) g

end Machine

end

end ExactMinCut.Section06.BaseTreeProgram

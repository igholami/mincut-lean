import Mathlib
import ExactMinCut.Model.Programs.MatulaStep
import ExactMinCut.Model.Programs.Frames

/-!
# A verified machine program: Matula's full recursion

Paper reference: §6.2 (the scale tests run Matula's 3-approximation [9, §3.5]). One level is
`MatulaStep.matulaStep` (MA ordering, minimum degree `δ`, contraction of the edges with
`h_e > δ/3`); this file runs the whole recursion on the machine.

**Aggregation (`aggProg`).** `matulaStep` needs a simple loopless graph, but a contracted graph has
loops and parallel edges. The aggregation reads the current multigraph `H` (`k` vertices, `mc`
edges; ends at word addresses `5U + 2e, 5U + 2e + 1`, capacities at real addresses `e`) and
* pass 0 clears a `k × k` table (flags at `7U + t`, real accumulators at `6U + t`);
* pass 1 flags entry `key(a, b) = min·k + max` of every non-loop edge `{a, b}` and adds its
  capacity there;
* pass 2 scans the table and writes every flagged entry `t` as edge `(t / k, t % k)` with the
  accumulated capacity, at word addresses `2j, 2j + 1` and real address `j`.
`aggProg_T`: the output is the graph `aggG H … m₂ g` for an enumeration `g` of the flagged entries;
`aggG_simple`, `aggG_loopless`, and `aggG_cut` (**every cut has the same capacity as in `H`**),
with `m₂ ≤ mc`. Cost `68 k² + 64 mc + 60`.

**The recursion (`matulaFull`).** While at least two vertices are left and no isolated vertex has
been found: aggregate, set the registers (`setupM`), run `matulaStep`, then (`postS`)
* if `δ > 0`: the running minimum `r` (real register `10`) becomes `min(r, δ)` (or `δ` the first
  time), and the contracted graph (written by `matulaStep` at `5U + …`) becomes the current graph;
* if `δ = 0`: an isolated vertex, so `λ = 0`, and the answer `min(r, 0)` is stored.
At the end the answer is in real register `11`.

**Correctness.** The invariant `RInv` says: any value within Matula's guarantee on the current
graph `H`, combined with `r`, is within the guarantee on the input graph `G`. It holds initially
(`rinv_init`), is kept by a level with `δ > 0` (`rinv_step`, from `MatulaStep.matulaStep_level`
and the cut equality of the aggregation), and gives the answer when `δ = 0` (`rinv_zero`) or at
most one vertex is left (`rinv_final`). Termination: every level with `δ > 0` removes a vertex.
The frames of `matulaStep` (registers `≥ 30`, real registers `≥ 5`, real memory below `U`) are
derived syntactically (`matulaStep_not_writes`, `matulaStep_no_rassign`, `matulaStep_rmem`).

**Results.**
* `matulaFull_triple`: with `n ≥ 2`, `n² + 3n + 4m + 2 ≤ U` and `8U < 2^w`, from the input layout
  above (registers `40, 41, 42, 43, 44 = n, m, 0, 0, U`), `matulaFull` halts with
  `λ(G) ≤ a ≤ 3 λ(G)` for the value `a` in real register `11`; cost `≤ fullCost n m`.
* `fullCost_le`: `fullCost n m ≤ 1500 n (n² + nm + n + m + 1) + 13`, i.e. `O(n (n² + nm))`.
* `triple_while`: a loop rule with a strictly decreasing measure.

**Relation to `MatulaRun`.** The guarantee is proved directly by the invariant above, for the
paper's step (contract edges with `h_e > δ/3`, as `matulaStep` does), not by matching
`MatulaRun`'s constructors (which also contract zero-capacity pairs).

**Not covered.** Linear time (the MA ordering is the naive scan and the aggregation uses a
`k × k` table); the input is taken at the base `5U`, where each level's contracted graph is
written.
-/

namespace ExactMinCut.Model.Programs.MatulaFull

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section06 Finset
open ExactMinCut.Model.Programs.MatulaStep
open ExactMinCut.Section08.RunProgram (lead lead_le Above above_frame)

lemma matulaStep_not_writes (r : ℕ) (hr : 30 ≤ r) : ¬ matulaStep.Writes r := by
  simp only [matulaStep, restProg, MAOrd.maProg, MAOrd.initLoop, MAOrd.initBody, MAOrd.roundLoop,
    MAOrd.roundBody, MAOrd.scanInit, MAOrd.scanLoop, MAOrd.scanBody,
    MAOrd.scanTest, MAOrd.setB, MAOrd.mark, MAOrd.edgeLoop, MAOrd.edgeBody, MAOrd.updEnd,
    MAOrd.incr, MAOrd.degProg, MAOrd.dInit, MAOrd.dInitBody, MAOrd.dEdge, MAOrd.dEdgeBody,
    MAOrd.dMin, MAOrd.dMinBody, Boruvka.zeroJ, cpLoop, cpBody, Boruvka.incJ, hLoopM, hBodyM,
    Boruvka.callCC, Boruvka.cLoop, Boruvka.cBody, CCLin.componentsLin, CCLin.setup,
    CCLin.initLoopL, CCLin.initBody, CCLin.buildLoop,
    CCLin.buildBody, CCLin.dfsLoop, CCLin.dfsBody, CCLin.busyS, CCLin.idleS, CCLin.scanS,
    CCLin.popS, CCLin.pushS, CCLin.openS, Stmt.Writes]
  simp only [false_or, or_false]
  omega

lemma matulaStep_no_rassign (r : ℕ) (hr : 5 ≤ r) : ¬ RAssigns r matulaStep := by
  simp only [matulaStep, restProg, MAOrd.maProg, MAOrd.initLoop, MAOrd.initBody, MAOrd.roundLoop,
    MAOrd.roundBody, MAOrd.scanInit, MAOrd.scanLoop, MAOrd.scanBody,
    MAOrd.scanTest, MAOrd.setB, MAOrd.mark, MAOrd.edgeLoop, MAOrd.edgeBody, MAOrd.updEnd,
    MAOrd.incr, MAOrd.degProg, MAOrd.dInit, MAOrd.dInitBody, MAOrd.dEdge, MAOrd.dEdgeBody,
    MAOrd.dMin, MAOrd.dMinBody, Boruvka.zeroJ, cpLoop, cpBody, Boruvka.incJ, hLoopM, hBodyM,
    Boruvka.callCC, Boruvka.cLoop, Boruvka.cBody, CCLin.componentsLin, CCLin.setup,
    CCLin.initLoopL, CCLin.initBody, CCLin.buildLoop,
    CCLin.buildBody, CCLin.dfsLoop, CCLin.dfsBody, CCLin.busyS, CCLin.idleS, CCLin.scanS,
    CCLin.popS, CCLin.pushS, CCLin.openS, RAssigns]
  simp only [false_or, or_false]
  omega

/-- The real-store bases of the MA ordering and degree programs. -/
def Rs4 (r : ℕ) : Prop := r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15

lemma rabove_front : RAbove Rs4 (.seq MAOrd.maProg MAOrd.degProg) := by
  simp [Rs4, RAbove, MAOrd.maProg, MAOrd.initLoop, MAOrd.initBody,
    MAOrd.roundLoop,
    MAOrd.roundBody, MAOrd.scanInit, MAOrd.scanLoop, MAOrd.scanBody,
    MAOrd.scanTest, MAOrd.setB, MAOrd.mark, MAOrd.edgeLoop, MAOrd.edgeBody, MAOrd.updEnd,
    MAOrd.incr, MAOrd.degProg, MAOrd.dInit, MAOrd.dInitBody, MAOrd.dEdge, MAOrd.dEdgeBody,
    MAOrd.dMin, MAOrd.dMinBody, MAOrd.at_, lead]

lemma rest_no_rstore : ¬ restProg.RStores := by
  simp [Stmt.RStores, restProg, Boruvka.zeroJ, cpLoop, cpBody, Boruvka.incJ, hLoopM, hBodyM,
    Boruvka.callCC, Boruvka.cLoop, Boruvka.cBody, CCLin.componentsLin, CCLin.setup,
    CCLin.initLoopL, CCLin.initBody, CCLin.buildLoop,
    CCLin.buildBody, CCLin.dfsLoop, CCLin.dfsBody, CCLin.busyS, CCLin.idleS, CCLin.scanS,
    CCLin.popS, CCLin.pushS, CCLin.openS]

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Real-memory frame of `matulaStep`.** Real memory below the lowest real base `L` (registers
`12–15`) is unchanged. -/
theorem matulaStep_rmem (L N : ℕ) (st : State) (o : Outcome) (st' : State) (c : ℕ)
    (h : exec w p ω N matulaStep st = some (o, st', c)) (hR : ∀ r, Rs4 r → L ≤ st.regs r) :
    ∀ x, x < L → st'.rmem x = st.rmem x := by
  obtain _ | N := N
  · simp [exec] at h
  rw [matulaStep, exec_seq_eq] at h
  rcases h1 : exec w p ω N (.seq MAOrd.maProg MAOrd.degProg) st with _ | ⟨o1, st1, c1⟩
  · rw [h1] at h; simp at h
  · have F := (rabove_frame Rs4 L N _ st o1 st1 c1 h1 rabove_front hR).2
    rw [h1] at h
    cases o1 with
    | returned v =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h; exact F
    | normal =>
      simp only at h
      rcases h2 : exec w p ω N restProg st1 with _ | ⟨o2, st2, c2⟩
      · rw [h2] at h; simp at h
      · rw [h2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        intro x hx
        rw [ExactMinCut.Model.rmem_frame N _ _ _ _ _ h2 rest_no_rstore, F x hx]

/-! ### Aggregation, mathematically -/

section AggMath

/-- The table index of the unordered pair `{a, b}` (smaller end first). -/
def key (k a b : ℕ) : ℕ := if a < b then a * k + b else b * k + a

lemma key_decode {k a b : ℕ} (ha : a < k) (hb : b < k) (hab : a ≠ b) :
    key k a b < k * k ∧ key k a b / k = min a b ∧ key k a b % k = max a b ∧ min a b < max a b := by
  have hk : 0 < k := by omega
  unfold key
  split_ifs with h
  · refine ⟨by nlinarith, ?_, ?_, ?_⟩
    · rw [show a * k + b = b + k * a by ring, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hb]
      simp [min_eq_left h.le]
    · rw [show a * k + b = b + k * a by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      simp [max_eq_right h.le]
    · simp [min_eq_left h.le, max_eq_right h.le, h]
  · have h' : b < a := by omega
    refine ⟨by nlinarith, ?_, ?_, ?_⟩
    · rw [show b * k + a = a + k * b by ring, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt ha]
      simp [min_eq_right h'.le]
    · rw [show b * k + a = a + k * b by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      simp [max_eq_left h'.le]
    · simp [min_eq_right h'.le, max_eq_left h'.le, h']

variable {k mc : ℕ} (H : Multigraph (Fin k) (Fin mc))

/-- The table index of edge `e`. -/
def pk (e : Fin mc) : ℕ := key k (H.ends e).1 (H.ends e).2

/-- The non-loop edges. -/
def NL : Finset (Fin mc) := univ.filter fun e => (H.ends e).1 ≠ (H.ends e).2

/-- The table indices hit by the non-loop edges among the first `j`. -/
def Fpre (j : ℕ) : Finset ℕ := ((NL H).filter fun e : Fin mc => (e : ℕ) < j).image (pk H)

/-- The accumulated capacity at table index `t` after the first `j` edges. -/
noncomputable def Apre (j t : ℕ) : ℝ :=
  ∑ e ∈ (NL H).filter (fun e : Fin mc => (e : ℕ) < j ∧ pk H e = t), H.cap e

lemma Apre_nonneg (j t : ℕ) : 0 ≤ Apre H j t := sum_nonneg fun e _ => H.cap_nonneg e

lemma Fpre_zero : Fpre H 0 = ∅ := by simp [Fpre]

lemma Apre_zero (t : ℕ) : Apre H 0 t = 0 := by simp [Apre]

lemma pk_mem {e : Fin mc} (he : e ∈ NL H) :
    pk H e < k * k ∧ pk H e / k < pk H e % k := by
  have hne : ((H.ends e).1 : ℕ) ≠ (H.ends e).2 := fun h =>
    (mem_filter.1 he).2 (Fin.ext h)
  obtain ⟨h1, h2, h3, h4⟩ := key_decode (H.ends e).1.2 (H.ends e).2.2 hne
  exact ⟨h1, by unfold pk; rw [h2, h3]; exact h4⟩

lemma mem_Fpre_full {t : ℕ} (ht : t ∈ Fpre H mc) : t < k * k ∧ t / k < t % k := by
  obtain ⟨e, he, rfl⟩ := mem_image.1 ht
  exact pk_mem H (mem_filter.1 he).1

lemma Fpre_succ {j : ℕ} (hj : j < mc) :
    Fpre H (j + 1) = if ((H.ends ⟨j, hj⟩).1 = (H.ends ⟨j, hj⟩).2) then Fpre H j
      else insert (pk H ⟨j, hj⟩) (Fpre H j) := by
  have hsplit : (NL H).filter (fun e : Fin mc => (e : ℕ) < j + 1) =
      if ((H.ends ⟨j, hj⟩).1 = (H.ends ⟨j, hj⟩).2) then (NL H).filter (fun e : Fin mc => (e : ℕ) < j)
      else insert ⟨j, hj⟩ ((NL H).filter (fun e : Fin mc => (e : ℕ) < j)) := by
    ext e
    split_ifs with h
    · simp only [mem_filter, NL, mem_univ, true_and]
      constructor
      · rintro ⟨hne, hlt⟩
        refine ⟨hne, ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | heq
        · exact hlt
        · exact absurd (by rw [show e = ⟨j, hj⟩ from Fin.ext heq]; exact h) hne
      · rintro ⟨hne, hlt⟩; exact ⟨hne, by omega⟩
    · simp only [mem_insert, mem_filter, NL, mem_univ, true_and]
      constructor
      · rintro ⟨hne, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | heq
        · exact Or.inr ⟨hne, hlt⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hne, hlt⟩)
        · exact ⟨h, by simp⟩
        · exact ⟨hne, by omega⟩
  unfold Fpre
  rw [hsplit]
  split_ifs <;> simp [image_insert]

lemma Apre_succ {j : ℕ} (hj : j < mc) (t : ℕ) :
    Apre H (j + 1) t = Apre H j t +
      if ((H.ends ⟨j, hj⟩).1 ≠ (H.ends ⟨j, hj⟩).2 ∧ pk H ⟨j, hj⟩ = t) then H.cap ⟨j, hj⟩
      else 0 := by
  unfold Apre
  split_ifs with h
  · have : (NL H).filter (fun e : Fin mc => (e : ℕ) < j + 1 ∧ pk H e = t) =
        insert ⟨j, hj⟩ ((NL H).filter (fun e : Fin mc => (e : ℕ) < j ∧ pk H e = t)) := by
      ext e
      simp only [mem_insert, mem_filter, NL, mem_univ, true_and]
      constructor
      · rintro ⟨hne, hlt, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | heq
        · exact Or.inr ⟨hne, hlt, hp⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hne, hlt, hp⟩)
        · exact ⟨h.1, by simp, h.2⟩
        · exact ⟨hne, by omega, hp⟩
    rw [this, sum_insert (by simp), add_comm]
  · have : (NL H).filter (fun e : Fin mc => (e : ℕ) < j + 1 ∧ pk H e = t) =
        (NL H).filter (fun e : Fin mc => (e : ℕ) < j ∧ pk H e = t) := by
      ext e
      simp only [mem_filter, NL, mem_univ, true_and]
      constructor
      · rintro ⟨hne, hlt, hp⟩
        refine ⟨hne, ?_, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | heq
        · exact hlt
        · exact absurd ⟨by rw [show e = ⟨j, hj⟩ from Fin.ext heq] at hne; exact hne,
            by rw [show e = ⟨j, hj⟩ from Fin.ext heq] at hp; exact hp⟩ h
      · rintro ⟨hne, hlt, hp⟩; exact ⟨hne, by omega, hp⟩
    rw [this, add_zero]

/-- An enumeration of `F` by `0, …, m₂ − 1`. -/
def Enum (F : Finset ℕ) (m2 : ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ i < m2, g i ∈ F) ∧ (∀ i < m2, ∀ i' < m2, g i = g i' → i = i') ∧ ∀ t ∈ F, ∃ i < m2, g i = t

/-- Residue as a vertex. -/
def finK (hk : 0 < k) (x : ℕ) : Fin k := ⟨x % k, Nat.mod_lt _ hk⟩

/-- **The aggregated graph** with the table entries enumerated by `g`. -/
noncomputable def aggG (hk : 0 < k) (m2 : ℕ) (g : ℕ → ℕ) : Multigraph (Fin k) (Fin m2) where
  ends j := (finK hk (g j / k), finK hk (g j))
  cap j := Apre H mc (g j)
  cap_nonneg _ := Apre_nonneg H _ _

variable {H}

lemma enum_props {m2 : ℕ} {g : ℕ → ℕ} (hg : Enum (Fpre H mc) m2 g) (j : Fin m2) :
    g j < k * k ∧ g j / k < g j % k := mem_Fpre_full H (hg.1 j j.2)

lemma aggG_loopless {hk : 0 < k} {m2 : ℕ} {g : ℕ → ℕ} (hg : Enum (Fpre H mc) m2 g)
    (j : Fin m2) : ((aggG H hk m2 g).ends j).1 ≠ ((aggG H hk m2 g).ends j).2 := by
  obtain ⟨h1, h2⟩ := enum_props hg j
  have hd : g j / k < k := Nat.div_lt_of_lt_mul h1
  intro h
  have := congrArg Fin.val h
  simp only [aggG, finK, Nat.mod_eq_of_lt hd] at this
  omega

lemma aggG_simple {hk : 0 < k} {m2 : ℕ} {g : ℕ → ℕ} (hg : Enum (Fpre H mc) m2 g) :
    Simple (aggG H hk m2 g) := by
  intro j j' h
  obtain ⟨h1, h2⟩ := enum_props hg j
  obtain ⟨h1', h2'⟩ := enum_props hg j'
  have hd : g j / k < k := Nat.div_lt_of_lt_mul h1
  have hd' : g j' / k < k := Nat.div_lt_of_lt_mul h1'
  simp only [aggG, finK, Fin.ext_iff, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have : g j = g j' := by
      rw [← Nat.div_add_mod (g j) k, ← Nat.div_add_mod (g j') k, ha, hb]
    exact Fin.ext (hg.2.1 j j.2 j' j'.2 this)
  · omega

/-- Crossing of a table index. -/
def crossT (hk : 0 < k) (S : Finset (Fin k)) (t : ℕ) : Prop :=
  (finK hk (t / k) ∈ S) ≠ (finK hk t ∈ S)

lemma crossT_pk (hk : 0 < k) (S : Finset (Fin k)) {e : Fin mc} (he : e ∈ NL H) :
    crossT hk S (pk H e) ↔ H.Crosses S e := by
  have hne : ((H.ends e).1 : ℕ) ≠ (H.ends e).2 := fun h =>
    (mem_filter.1 he).2 (Fin.ext h)
  obtain ⟨-, h2, h3, -⟩ := key_decode (H.ends e).1.2 (H.ends e).2.2 hne
  have v1 : ((finK hk (pk H e / k)) : ℕ) = min ((H.ends e).1 : ℕ) (H.ends e).2 := by
    simp only [finK, pk]; rw [h2]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_left _ _) (H.ends e).1.2)
  have v2 : ((finK hk (pk H e)) : ℕ) = max ((H.ends e).1 : ℕ) (H.ends e).2 := by
    simp only [finK, pk]; exact h3
  unfold crossT Multigraph.Crosses
  rcases lt_or_gt_of_ne hne with h | h
  · rw [show finK hk (pk H e / k) = (H.ends e).1 from Fin.ext (by rw [v1]; exact min_eq_left h.le),
      show finK hk (pk H e) = (H.ends e).2 from Fin.ext (by rw [v2]; exact max_eq_right h.le)]
  · rw [show finK hk (pk H e / k) = (H.ends e).2 from Fin.ext (by rw [v1]; exact min_eq_right h.le),
      show finK hk (pk H e) = (H.ends e).1 from Fin.ext (by rw [v2]; exact max_eq_left h.le)]
    exact ⟨fun h' h'' => h' h''.symm, fun h' h'' => h' h''.symm⟩

/-- **The aggregated graph has the same cuts.** -/
theorem aggG_cut {hk : 0 < k} {m2 : ℕ} {g : ℕ → ℕ} (hg : Enum (Fpre H mc) m2 g)
    (S : Finset (Fin k)) : (aggG H hk m2 g).cutCap S = H.cutCap S := by
  classical
  unfold Multigraph.cutCap Multigraph.capOf Multigraph.boundary
  rw [sum_filter, sum_filter]
  -- left side: re-index by `g`
  have hL : (∑ j : Fin m2, if (aggG H hk m2 g).Crosses S j then (aggG H hk m2 g).cap j else 0) =
      ∑ t ∈ Fpre H mc, if crossT hk S t then Apre H mc t else 0 := by
    refine sum_bij (fun j _ => g j) (fun j _ => hg.1 j j.2)
      (fun j _ j' _ h => Fin.ext (hg.2.1 j j.2 j' j'.2 h)) (fun t ht => ?_)
      (fun j _ => by unfold Multigraph.Crosses crossT; simp [aggG])
    obtain ⟨i, hi, rfl⟩ := hg.2.2 t ht
    exact ⟨⟨i, hi⟩, mem_univ _, rfl⟩
  rw [hL]
  have hA : ∀ t, Apre H mc t = ∑ e ∈ (NL H).filter (fun e => pk H e = t), H.cap e := by
    intro t; unfold Apre
    congr 1; ext e; simp
  have hR : (∑ t ∈ Fpre H mc, if crossT hk S t then Apre H mc t else 0) =
      ∑ t ∈ Fpre H mc, ∑ e ∈ (NL H).filter (fun e => pk H e = t),
        if H.Crosses S e then H.cap e else 0 := by
    refine sum_congr rfl fun t _ => ?_
    rw [hA]
    by_cases hc : crossT hk S t
    · simp only [hc, ↓reduceIte]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨heN, hpe⟩ := mem_filter.1 he
      simp only [(crossT_pk hk S heN).1 (hpe ▸ hc), ↓reduceIte]
    · simp only [hc, ↓reduceIte]; symm
      refine sum_eq_zero fun e he => ?_
      obtain ⟨heN, hpe⟩ := mem_filter.1 he
      have : ¬ H.Crosses S e := fun h => hc (hpe ▸ (crossT_pk hk S heN).2 h)
      simp only [this, ↓reduceIte]
  rw [hR, sum_fiberwise_of_maps_to (s := NL H) (t := Fpre H mc) (g := pk H)
    (fun e he => mem_image.2 ⟨e, mem_filter.2 ⟨he, e.2⟩, rfl⟩)]
  rw [← sum_filter_add_sum_filter_not univ (fun e : Fin mc => (H.ends e).1 ≠ (H.ends e).2)]
  have hz : ∑ e ∈ univ.filter (fun e : Fin mc => ¬(H.ends e).1 ≠ (H.ends e).2),
      (if H.Crosses S e then H.cap e else 0) = 0 := by
    refine sum_eq_zero fun e he => ?_
    have h := (mem_filter.1 he).2
    push Not at h
    simp [Multigraph.Crosses, h]
  rw [hz, add_zero]
  rfl

lemma card_Fpre_le : (Fpre H mc).card ≤ mc :=
  (card_image_le).trans ((card_filter_le _ _).trans ((card_filter_le _ _).trans (by simp)))

end AggMath

/-! ### The recursion invariant, mathematically -/

section InvMath

/-- Matula's guarantee for a value `a` on `G`: `λ ≤ a ≤ 3λ`. -/
def Guar {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (a : ℝ) : Prop :=
  G.minCut ≤ a ∧ a ≤ 3 * G.minCut

/-- The running minimum `r` (absent while `fl = 0`) combined with a value `aQ`. -/
noncomputable def Val (fl : ℕ) (r aQ : ℝ) : ℝ := if fl = 0 then aQ else min r aQ

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- **The recursion invariant.** For the current graph `H` (on `k` vertices) and the running
minimum `r` (flag `fl`): any value within the guarantee on `H`, combined with `r`, is within the
guarantee on the original graph `G`; with at most one vertex left, `r` itself is. -/
def RInv (fl : ℕ) (r : ℝ) {k mc : ℕ} (H : Multigraph (Fin k) (Fin mc)) : Prop :=
  (k ≤ 1 → fl ≠ 0) ∧
    ∀ aQ : ℝ, (1 < k → Guar H aQ) → Guar G (if 1 < k then Val fl r aQ else r)

lemma rinv_init (hn : 1 < n) (r : ℝ) : RInv G 0 r G := by
  refine ⟨fun h => absurd h (by omega), fun aQ h => ?_⟩
  simpa [hn, Val] using h hn

lemma minCut_congr {k E₁ E₂ : Type*} [Fintype k] [DecidableEq k] [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂] {H₁ : Multigraph k E₁} {H₂ : Multigraph k E₂}
    (h : ∀ S, H₁.cutCap S = H₂.cutCap S) : H₁.minCut = H₂.minCut := by
  have : H₁.cutCap = H₂.cutCap := funext h
  unfold Multigraph.minCut
  rw [this]

variable {G}

lemma val_step (fl : ℕ) (r δ aQ : ℝ) (c : ℕ) :
    Val fl r (if 1 < c then min δ aQ else δ) =
      if 1 < c then Val 1 (Val fl r δ) aQ else Val fl r δ := by
  unfold Val
  split_ifs <;> simp_all [min_assoc]

/-- **One level with `δ > 0`.** -/
theorem rinv_step {fl : ℕ} {r : ℝ} {k mc : ℕ} {H : Multigraph (Fin k) (Fin mc)}
    (hI : RInv G fl r H) (hk : 1 < k) {m2 : ℕ} (A : Multigraph (Fin k) (Fin m2))
    (hA : ∀ S, A.cutCap S = H.cutCap S) {δ : ℝ} {c : ℕ} {π : Fin k → Fin c}
    (hlev : ∀ aQ : ℝ, (1 < c → Guar (A.quotient π) aQ) →
      Guar A (if 1 < c then min δ aQ else δ)) :
    RInv G 1 (Val fl r δ) (A.quotient π) := by
  refine ⟨fun _ => one_ne_zero, fun aQ haQ => ?_⟩
  have hgA := hlev aQ haQ
  have hgH : Guar H (if 1 < c then min δ aQ else δ) := by
    unfold Guar at hgA ⊢; rwa [← minCut_congr hA]
  have := hI.2 _ (fun _ => hgH)
  simp only [hk, ↓reduceIte] at this
  rwa [val_step] at this

/-- **A level with `δ = 0`** (an isolated vertex): the answer is `Val fl r 0`. -/
theorem rinv_zero {fl : ℕ} {r : ℝ} {k mc : ℕ} {H : Multigraph (Fin k) (Fin mc)}
    (hI : RInv G fl r H) (hk : 1 < k) {m2 : ℕ} (A : Multigraph (Fin k) (Fin m2))
    (hA : ∀ S, A.cutCap S = H.cutCap S) (hδ : IsMinDeg A 0) : Guar G (Val fl r 0) := by
  obtain ⟨⟨v, hv⟩, -⟩ := hδ
  have hcard : 1 < Fintype.card (Fin k) := by simpa using hk
  obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card hcard v
  have hcut : Multigraph.IsCut ({v} : Finset (Fin k)) := by
    refine ⟨singleton_nonempty v, fun h => hu ?_⟩
    have : u ∈ ({v} : Finset (Fin k)) := h ▸ mem_univ u
    exact mem_singleton.1 this
  have h0 : A.minCut = 0 := le_antisymm (hv ▸ A.minCut_le hcut) A.minCut_nonneg
  have hH : Guar H 0 := by
    unfold Guar; rw [← minCut_congr hA, h0]; norm_num
  have := hI.2 0 (fun _ => hH)
  simpa only [hk, ↓reduceIte] using this

/-- **At most one vertex left**: the running minimum is the answer. -/
theorem rinv_final {fl : ℕ} {r : ℝ} {k mc : ℕ} {H : Multigraph (Fin k) (Fin mc)}
    (hI : RInv G fl r H) (hk : k ≤ 1) : Guar G r := by
  have := hI.2 0 (fun h => absurd h (by omega))
  have hk' : ¬ 1 < k := by omega
  simpa only [hk', ↓reduceIte] using this

lemma ite_lt_eq_min (r δ : ℝ) : (if δ < r then δ else r) = min r δ := by
  rw [min_def]; split_ifs <;> first | rfl | linarith

end InvMath

/-! ### The aggregation program -/

section AggProg

open MAOrd (X_assign X_store X_rstore X_seq X_condT X_condF X_nop X_fin incr)
open Boruvka (lift for_triple)

/-- `reg a + reg b`. -/
def addR (a b : ℕ) : Expr := .bin .add (.reg a) (.reg b)

/-- The address `Co + 2j + off` (`Co` in register `34`, `j` in register `30`). -/
def coA (off : ℕ) : Expr :=
  .bin .add (.bin .add (.reg 34) (.bin .mul (.const 2) (.reg 30))) (.const off)

/-- Set-up: `kk := k·k`, `Co := 5U`, `RT := 6U`, `FT := 7U`, `t := 0`. -/
def aggSetup : Stmt :=
  .seq (.assign 33 (.bin .mul (.reg 40) (.reg 40)))
    (.seq (.assign 34 (.bin .mul (.const 5) (.reg 44)))
      (.seq (.assign 35 (.bin .mul (.const 6) (.reg 44)))
        (.seq (.assign 36 (.bin .mul (.const 7) (.reg 44))) (.assign 30 (.const 0)))))

/-- Pass 0 body: clear the flag and the accumulator of table entry `t`. -/
def p0Body : Stmt :=
  .seq (.store (addR 36 30) (.const 0)) (.seq (.rstore (addR 35 30) .zero) (incr 30))

/-- Pass 0. -/
def p0 : Stmt := .loop (.bin .lt (.reg 30) (.reg 33)) p0Body

/-- The key computation of pass 1. -/
def keyS : Stmt :=
  .cond (.bin .lt (.reg 31) (.reg 32))
    (.assign 37 (.bin .add (.bin .mul (.reg 31) (.reg 40)) (.reg 32)))
    (.assign 37 (.bin .add (.bin .mul (.reg 32) (.reg 40)) (.reg 31)))

/-- Pass 1, a non-loop edge: flag its table entry and add its capacity there. -/
def p1Edge : Stmt :=
  .seq keyS (.seq (.store (addR 36 37) (.const 1))
    (.rstore (addR 35 37) (.add (.load (addR 35 37)) (.load (.reg 30)))))

/-- Pass 1 body: edge `j` with ends `a, b`. -/
def p1Body : Stmt :=
  .seq (.assign 31 (.load (coA 0)))
    (.seq (.assign 32 (.load (coA 1)))
      (.seq (.cond (.bin .eq (.reg 31) (.reg 32)) .nop p1Edge) (incr 30)))

/-- Pass 1. -/
def p1 : Stmt := .loop (.bin .lt (.reg 30) (.reg 41)) p1Body

/-- Pass 2 body: a flagged entry `t` becomes output edge `j₂` (register `45`). -/
def p2Body : Stmt :=
  .seq (.cond (.load (addR 36 30))
      (.seq (.store (.bin .mul (.const 2) (.reg 45)) (.bin .div (.reg 30) (.reg 40)))
        (.seq (.store (.bin .add (.bin .mul (.const 2) (.reg 45)) (.const 1))
            (.bin .mod (.reg 30) (.reg 40)))
          (.seq (.rstore (.reg 45) (.load (addR 35 30))) (incr 45))))
      .nop)
    (incr 30)

/-- Pass 2. -/
def p2 : Stmt := .loop (.bin .lt (.reg 30) (.reg 33)) p2Body

/-- **The aggregation program.** -/
def aggProg : Stmt :=
  .seq aggSetup (.seq p0 (.seq (.assign 30 (.const 0)) (.seq p1
    (.seq (.assign 30 (.const 0)) (.seq (.assign 45 (.const 0)) p2)))))

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The size constraints of the aggregation. -/
structure AggOK (w U k mc : ℕ) : Prop where
  hk : 0 < k
  hkk : k * k ≤ U
  hm : 2 * mc ≤ U
  hW : 8 * U < 2 ^ w

/-! #### Pass 0 -/

/-- Pass-0 invariant relative to the state `s1` after the set-up. -/
def J0 (U k : ℕ) (s1 : State) (t : ℕ) (st : State) : Prop :=
  st.regs 30 = t ∧ (∀ r, r ≠ 30 → st.regs r = s1.regs r) ∧ st.rregs = s1.rregs ∧
    (∀ x, ¬(7 * U ≤ x ∧ x < 7 * U + k * k) → st.mem x = s1.mem x) ∧
    (∀ i < t, st.mem (7 * U + i) = 0) ∧
    (∀ x, ¬(6 * U ≤ x ∧ x < 6 * U + k * k) → st.rmem x = s1.rmem x) ∧
    (∀ i < t, st.rmem (6 * U + i) = 0)

/-- The registers after the set-up. -/
def SetRegs (U k : ℕ) (st : State) : Prop :=
  st.regs 33 = k * k ∧ st.regs 34 = 5 * U ∧ st.regs 35 = 6 * U ∧ st.regs 36 = 7 * U ∧
    st.regs 40 = k ∧ st.regs 44 = U

theorem p0Body_T {U k mc : ℕ} (hok : AggOK w U k mc) {s1 : State} (hs : SetRegs U k s1)
    (t : ℕ) (ht : t < k * k) :
    Triple w p ω (J0 U k s1 t) p0Body (fun o st => o = .normal ∧ J0 U k s1 (t + 1) st) 20 := by
  refine lift fun st hJ => ?_
  obtain ⟨h30, hr, hrr, hm, hm0, hrm, hrm0⟩ := hJ
  obtain ⟨-, -, h35, h36, -, -⟩ := hs
  have hkk := hok.hkk; have hW := hok.hW
  have h1kk : 1 ≤ k * k := Nat.mul_pos hok.hk hok.hk
  have hw7 : 7 * U + t < 2 ^ w := by omega
  have hw6 : 6 * U + t < 2 ^ w := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have hw0 : 0 < 2 ^ w := by omega
  have e1 : (addR 36 30).eval w st = some (7 * U + t) := by
    simp [addR, Expr.eval, BinOp.eval, hr 36 (by norm_num), h36, h30, hw7]
  let sA : State :=
    { st with mem := Function.update st.mem (7 * U + t) 0, touched := st.touch (7 * U + t) }
  let sB : State :=
    { sA with rmem := Function.update sA.rmem (6 * U + t) 0, touched := sA.touch (6 * U + t) }
  have e2 : (addR 35 30).eval w sA = some (6 * U + t) := by
    simp [sA, addR, Expr.eval, BinOp.eval, hr 35 (by norm_num), h35, h30, hw6]
  have e3 : (Expr.bin .add (.reg 30) (.const 1)).eval w sB = some (t + 1) := by
    simp [sB, sA, Expr.eval, BinOp.eval, h30, show t + 1 < 2 ^ w by omega, hw1]
  have h := X_seq (X_store (w := w) (p := p) (ω := ω) (e := .const 0) (v := 0) e1
      (by simp [Expr.eval, hw0]))
    (X_seq (X_rstore (st := sA) (e := .zero) (v := 0) e2 (by simp [RExpr.eval]))
      (X_assign (st := sB) (r := 30) e3))
  refine X_fin h ?_ (by simp [Expr.size, RExpr.size, addR])
  refine ⟨rfl, by simp, fun r hr' => by simp [sB, sA, hr', hr r hr'], by simpa [sB, sA] using hrr,
    fun x hx => ?_, fun i hi => ?_, fun x hx => ?_, fun i hi => ?_⟩
  · simp only [sB, sA]
    rw [Function.update_of_ne (by omega)]; exact hm x hx
  · simp only [sB, sA, Function.update_apply]
    split_ifs with h
    · rfl
    · exact hm0 i (by omega)
  · simp only [sB, sA]
    rw [Function.update_of_ne (by omega)]; exact hrm x hx
  · simp only [sB, sA, Function.update_apply]
    split_ifs with h
    · rfl
    · exact hrm0 i (by omega)

/-! #### Pass 1 -/

theorem key_T {st : State} {a b k : ℕ} (h31 : st.regs 31 = a) (h32 : st.regs 32 = b)
    (h40 : st.regs 40 = k) (ha : a < k) (hb : b < k) (hW : k * k < 2 ^ w) :
    Triple w p ω (· = st) keyS
      (fun o x => o = .normal ∧ x = { st with regs := Function.update st.regs 37 (key k a b) })
      10 := by
  have hak : a * k + b < k * k := by nlinarith
  have hbk : b * k + a < k * k := by nlinarith
  have h1 : a * k < 2 ^ w := by omega
  have h2 : b * k < 2 ^ w := by omega
  have hw1 : 1 < 2 ^ w := by
    rcases Nat.eq_zero_or_pos k with h | h
    · omega
    · have : 1 ≤ k * k := Nat.mul_pos h h; omega
  by_cases hab : a < b
  · have e : (Expr.bin .lt (.reg 31) (.reg 32)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h31, h32, hab, hw1]
    have ea : (Expr.bin .add (.bin .mul (.reg 31) (.reg 40)) (.reg 32)).eval w st =
        some (key k a b) := by
      simp [Expr.eval, BinOp.eval, h31, h32, h40, key, hab, h1, show a * k + b < 2 ^ w by omega]
    exact X_condT e one_ne_zero (X_assign ea)
  · have e : (Expr.bin .lt (.reg 31) (.reg 32)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, h31, h32, hab]
    have ea : (Expr.bin .add (.bin .mul (.reg 32) (.reg 40)) (.reg 31)).eval w st =
        some (key k a b) := by
      simp [Expr.eval, BinOp.eval, h31, h32, h40, key, hab, h2, show b * k + a < 2 ^ w by omega]
    exact X_condF e (X_assign ea)

/-- The data of the current graph `H`: edge `e`'s ends at `5U + 2e, 5U + 2e + 1`, its capacity at
real address `e`. -/
def HData {k mc : ℕ} (H : Multigraph (Fin k) (Fin mc)) (U : ℕ) (st : State) : Prop :=
  ∀ e : Fin mc, st.mem (5 * U + 2 * e) = (H.ends e).1 ∧ st.mem (5 * U + 2 * e + 1) = (H.ends e).2 ∧
    st.rmem e = H.cap e

/-- Pass-1 invariant relative to the state `s2` at the start of the pass. -/
def J1 {k mc : ℕ} (H : Multigraph (Fin k) (Fin mc)) (U : ℕ) (s2 : State) (j : ℕ)
    (st : State) : Prop :=
  st.regs 30 = j ∧ (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 37 → st.regs r = s2.regs r) ∧
    st.rregs = s2.rregs ∧
    (∀ x, ¬(7 * U ≤ x ∧ x < 7 * U + k * k) → st.mem x = s2.mem x) ∧
    (∀ t < k * k, st.mem (7 * U + t) = if t ∈ Fpre H j then 1 else 0) ∧
    (∀ x, ¬(6 * U ≤ x ∧ x < 6 * U + k * k) → st.rmem x = s2.rmem x) ∧
    (∀ t < k * k, st.rmem (6 * U + t) = Apre H j t)

theorem p1Body_T {U k mc : ℕ} (hok : AggOK w U k mc) {H : Multigraph (Fin k) (Fin mc)}
    {s2 : State} (hs : SetRegs U k s2) (hd : HData H U s2) (j : ℕ) (hj : j < mc) :
    Triple w p ω (J1 H U s2 j) p1Body (fun o st => o = .normal ∧ J1 H U s2 (j + 1) st) 60 := by
  refine lift fun st hJ => ?_
  obtain ⟨h30, hr, hrr, hm, hmF, hrm, hrR⟩ := hJ
  obtain ⟨-, h34, h35, h36, h40, -⟩ := hs
  have hkk := hok.hkk; have hW := hok.hW; have hm2 := hok.hm
  have h1kk : 1 ≤ k * k := Nat.mul_pos hok.hk hok.hk
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have hwne : w ≠ 0 := by rintro rfl; simp at hw1
  set e : Fin mc := ⟨j, hj⟩ with he
  obtain ⟨da, db, dc⟩ := hd e
  set a : ℕ := ((H.ends e).1 : ℕ) with ha_def
  set b : ℕ := ((H.ends e).2 : ℕ) with hb_def
  have hak : a < k := (H.ends e).1.2
  have hbk : b < k := (H.ends e).2.2
  have r34 : st.regs 34 = 5 * U := (hr 34 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).trans h34
  have r35 : st.regs 35 = 6 * U := (hr 35 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).trans h35
  have r36 : st.regs 36 = 7 * U := (hr 36 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).trans h36
  have r40 : st.regs 40 = k := (hr 40 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).trans h40
  have ma : st.mem (5 * U + 2 * j) = a := by
    rw [hm _ (by omega)]; exact da
  have mb : st.mem (5 * U + 2 * j + 1) = b := by
    rw [hm _ (by omega)]; exact db
  have ea : (Expr.load (coA 0)).eval w st = some a := by
    simp [coA, Expr.eval, BinOp.eval, r34, h30, show 2 * j < 2 ^ w by omega,
      show 5 * U + 2 * j < 2 ^ w by omega, ma, hw2]
  let sA : State := { st with regs := Function.update st.regs 31 a }
  have eb : (Expr.load (coA 1)).eval w sA = some b := by
    simp [sA, coA, Expr.eval, BinOp.eval, r34, h30, show 2 * j < 2 ^ w by omega,
      show 5 * U + 2 * j < 2 ^ w by omega, show 5 * U + 2 * j + 1 < 2 ^ w by omega, mb, hw2,
      hwne]
  let sB : State := { sA with regs := Function.update sA.regs 32 b }
  have hB31 : sB.regs 31 = a := by simp [sB, sA]
  have hB32 : sB.regs 32 = b := by simp [sB, sA]
  have hB30 : sB.regs 30 = j := by simp [sB, sA, h30]
  have hB40 : sB.regs 40 = k := by simp [sB, sA, r40]
  have hB35 : sB.regs 35 = 6 * U := by simp [sB, sA, r35]
  have hB36 : sB.regs 36 = 7 * U := by simp [sB, sA, r36]
  have hinc : ∀ s : State, s.regs 30 = j →
      (Expr.bin .add (.reg 30) (.const 1)).eval w s = some (j + 1) := by
    intro s hs; simp [Expr.eval, BinOp.eval, hs, hw1, show j + 1 < 2 ^ w by omega]
  by_cases hab : a = b
  · -- a loop
    have eq1 : (Expr.bin .eq (.reg 31) (.reg 32)).eval w sB = some 1 := by
      simp [Expr.eval, BinOp.eval, hB31, hB32, hab, hw1]
    have h := X_seq (X_assign (w := w) (p := p) (ω := ω) (r := 31) ea)
      (X_seq (X_assign (st := sA) (r := 32) eb)
        (X_seq (X_condT (st := sB) (t := p1Edge) eq1 one_ne_zero X_nop)
          (X_assign (st := sB) (r := 30) (hinc sB hB30))))
    refine X_fin h ?_ (by simp [Expr.size, coA])
    have hloop : (H.ends e).1 = (H.ends e).2 := Fin.ext hab
    refine ⟨rfl, by simp, fun r h0 h1 h2 h3 => by simp [sB, sA, h0, h1, h2, hr r h0 h1 h2 h3],
      by simpa [sB, sA] using hrr, fun x hx => by simpa [sB, sA] using hm x hx,
      fun t ht => ?_, fun x hx => by simpa [sB, sA] using hrm x hx, fun t ht => ?_⟩
    · simp only [sB, sA]
      rw [hmF t ht, Fpre_succ H hj, ← he]; simp [hloop]
    · simp only [sB, sA]
      rw [hrR t ht, Apre_succ H hj, ← he]; simp [hloop]
  · -- a proper edge
    have eq0 : (Expr.bin .eq (.reg 31) (.reg 32)).eval w sB = some 0 := by
      simp [Expr.eval, BinOp.eval, hB31, hB32, hab]
    set κ := key k a b with hκ
    obtain ⟨hκk, -, -, -⟩ := key_decode hak hbk hab
    let sC : State := { sB with regs := Function.update sB.regs 37 κ }
    have hC37 : sC.regs 37 = κ := by simp [sC]
    have eF : (addR 36 37).eval w sC = some (7 * U + κ) := by
      simp [sC, addR, Expr.eval, BinOp.eval, hB36, show 7 * U + κ < 2 ^ w by omega]
    let sD : State := { sC with mem := Function.update sC.mem (7 * U + κ) 1,
                                touched := sC.touch (7 * U + κ) }
    have eR : (addR 35 37).eval w sD = some (6 * U + κ) := by
      simp [sD, sC, addR, Expr.eval, BinOp.eval, hB35, show 6 * U + κ < 2 ^ w by omega]
    have eV : (RExpr.add (.load (addR 35 37)) (.load (.reg 30))).eval w sD =
        some (Apre H j κ + H.cap e) := by
      simp only [RExpr.eval, Expr.eval, eR, Option.map_some]
      simp [sD, sC, sB, sA, h30]
      rw [hrR κ hκk, hrm j (by omega), dc]
    let sE : State := { sD with rmem := Function.update sD.rmem (6 * U + κ) (Apre H j κ + H.cap e),
                                touched := sD.touch (6 * U + κ) }
    have hE30 : sE.regs 30 = j := by simp [sE, sD, sC, hB30]
    have h := X_seq (X_assign (w := w) (p := p) (ω := ω) (r := 31) ea)
      (X_seq (X_assign (st := sA) (r := 32) eb)
        (X_seq (X_condF (st := sB) (s := .nop) eq0
          (X_seq (key_T hB31 hB32 hB40 hak hbk (by omega))
            (X_seq (X_store (st := sC) (e := .const 1) (v := 1) eF (by simp [Expr.eval, hw1]))
              (X_rstore (st := sD) eR eV))))
          (X_assign (st := sE) (r := 30) (hinc sE hE30))))
    refine X_fin h ?_ (by simp [Expr.size, RExpr.size, addR, coA])
    have hnl : (H.ends e).1 ≠ (H.ends e).2 := fun h' => hab (congrArg Fin.val h')
    have hpk : pk H e = κ := rfl
    refine ⟨rfl, by simp, fun r h0 h1 h2 h3 => by simp [sE, sD, sC, sB, sA, h0, h1, h2, h3,
      hr r h0 h1 h2 h3], by simpa [sE, sD, sC, sB, sA] using hrr, fun x hx => ?_,
      fun t ht => ?_, fun x hx => ?_, fun t ht => ?_⟩
    · simp only [sE, sD, sC, sB, sA]
      rw [Function.update_of_ne (by omega)]; exact hm x hx
    · simp only [sE, sD, sC, sB, sA]
      rw [Fpre_succ H hj, ← he]
      simp only [hnl, ↓reduceIte, hpk]
      by_cases htk : t = κ
      · subst htk; simp
      · rw [Function.update_of_ne (by omega), hmF t ht]
        simp [htk]
    · simp only [sE, sD, sC, sB, sA]
      rw [Function.update_of_ne (by omega)]; exact hrm x hx
    · simp only [sE, sD, sC, sB, sA]
      rw [Apre_succ H hj, ← he, hpk]
      by_cases htk : t = κ
      · subst htk; simp [hnl]
      · rw [Function.update_of_ne (by omega), hrR t ht]
        simp [Ne.symm htk]

/-! #### Pass 2 -/

/-- The number of flagged entries below `t`. -/
def cnt (F : Finset ℕ) (t : ℕ) : ℕ := (F.filter (· < t)).card

lemma cnt_succ (F : Finset ℕ) (t : ℕ) : cnt F (t + 1) = if t ∈ F then cnt F t + 1 else cnt F t := by
  unfold cnt
  split_ifs with h
  · rw [show F.filter (· < t + 1) = insert t (F.filter (· < t)) by
      ext u; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨hu, hlt⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
        · exact Or.inr ⟨hu, hlt⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hu, hlt⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨hu, by omega⟩]
    rw [card_insert_of_notMem (by simp)]
  · congr 1; ext u; simp only [mem_filter]; constructor
    · rintro ⟨hu, hlt⟩; refine ⟨hu, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
      · exact hlt
      · exact absurd hu h
    · rintro ⟨hu, hlt⟩; exact ⟨hu, by omega⟩

lemma cnt_le (F : Finset ℕ) (t : ℕ) : cnt F t ≤ F.card := card_filter_le _ _

/-- Pass-2 invariant relative to the state `s3` at the start of the pass. -/
def J2 {k mc : ℕ} (H : Multigraph (Fin k) (Fin mc)) (s3 : State) (t : ℕ) (st : State) : Prop :=
  st.regs 30 = t ∧ st.regs 45 = cnt (Fpre H mc) t ∧
    (∀ r, r ≠ 30 → r ≠ 45 → st.regs r = s3.regs r) ∧ st.rregs = s3.rregs ∧
    (∀ x, 2 * mc ≤ x → st.mem x = s3.mem x) ∧ (∀ x, mc ≤ x → st.rmem x = s3.rmem x) ∧
    ∃ g : ℕ → ℕ, (∀ i < cnt (Fpre H mc) t, g i ∈ Fpre H mc ∧ g i < t) ∧
      (∀ i < cnt (Fpre H mc) t, ∀ i' < cnt (Fpre H mc) t, g i = g i' → i = i') ∧
      (∀ u ∈ Fpre H mc, u < t → ∃ i < cnt (Fpre H mc) t, g i = u) ∧
      ∀ i < cnt (Fpre H mc) t, st.mem (2 * i) = g i / k ∧ st.mem (2 * i + 1) = g i % k ∧
        st.rmem i = Apre H mc (g i)

/-- The table after pass 1. -/
def Table {k mc : ℕ} (H : Multigraph (Fin k) (Fin mc)) (U : ℕ) (st : State) : Prop :=
  (∀ t < k * k, st.mem (7 * U + t) = if t ∈ Fpre H mc then 1 else 0) ∧
    ∀ t < k * k, st.rmem (6 * U + t) = Apre H mc t

theorem p2Body_T {U k mc : ℕ} (hok : AggOK w U k mc) {H : Multigraph (Fin k) (Fin mc)}
    {s3 : State} (hs : SetRegs U k s3) (ht3 : Table H U s3) (t : ℕ) (ht : t < k * k) :
    Triple w p ω (J2 H s3 t) p2Body (fun o st => o = .normal ∧ J2 H s3 (t + 1) st) 40 := by
  refine lift fun st hJ => ?_
  obtain ⟨h30, h45, hr, hrr, hm, hrm, g, hg1, hg2, hg3, hg4⟩ := hJ
  obtain ⟨-, -, h35, h36, h40, -⟩ := hs
  obtain ⟨hTF, hTA⟩ := ht3
  have hkk := hok.hkk; have hW := hok.hW; have hm2 := hok.hm
  have h1kk : 1 ≤ k * k := Nat.mul_pos hok.hk hok.hk
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have hwne : w ≠ 0 := by rintro rfl; simp at hw1
  obtain ⟨c, hc⟩ : ∃ c, cnt (Fpre H mc) t = c := ⟨_, rfl⟩
  rw [hc] at h45 hg1 hg2 hg3 hg4
  have r35 : st.regs 35 = 6 * U := (hr 35 (by norm_num) (by norm_num)).trans h35
  have r36 : st.regs 36 = 7 * U := (hr 36 (by norm_num) (by norm_num)).trans h36
  have r40 : st.regs 40 = k := (hr 40 (by norm_num) (by norm_num)).trans h40
  have hFlag : st.mem (7 * U + t) = if t ∈ Fpre H mc then 1 else 0 := by
    rw [hm _ (by omega)]; exact hTF t ht
  have hAcc : st.rmem (6 * U + t) = Apre H mc t := by
    rw [hrm _ (by omega)]; exact hTA t ht
  have eFl : (Expr.load (addR 36 30)).eval w st = some (if t ∈ Fpre H mc then 1 else 0) := by
    simp [addR, Expr.eval, BinOp.eval, r36, h30, show 7 * U + t < 2 ^ w by omega, hFlag]
  have hinc : ∀ s : State, s.regs 30 = t →
      (Expr.bin .add (.reg 30) (.const 1)).eval w s = some (t + 1) := by
    intro s hs; simp [Expr.eval, BinOp.eval, hs, hw1, show t + 1 < 2 ^ w by omega]
  have hcs := cnt_succ (Fpre H mc) t
  rw [hc] at hcs
  by_cases htF : t ∈ Fpre H mc
  · simp only [htF, ↓reduceIte] at eFl hcs
    have hcF : c + 1 ≤ (Fpre H mc).card := by
      have := cnt_le (Fpre H mc) (t + 1); rw [hcs] at this; exact this
    have hFc : (Fpre H mc).card ≤ mc := card_Fpre_le
    have e1 : (Expr.bin .mul (.const 2) (.reg 45)).eval w st = some (2 * c) := by
      simp [Expr.eval, BinOp.eval, h45, hw2, show 2 * c < 2 ^ w by omega]
    have ed : (Expr.bin .div (.reg 30) (.reg 40)).eval w st = some (t / k) := by
      simp [Expr.eval, BinOp.eval, h30, r40, show t / k < 2 ^ w from
        lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)]
    let sA : State := { st with mem := Function.update st.mem (2 * c) (t / k),
                                touched := st.touch (2 * c) }
    have e2 : (Expr.bin .add (.bin .mul (.const 2) (.reg 45)) (.const 1)).eval w sA =
        some (2 * c + 1) := by
      simp [sA, Expr.eval, BinOp.eval, h45, hw2, hwne, show 2 * c < 2 ^ w by omega,
        show 2 * c + 1 < 2 ^ w by omega]
    have emod : (Expr.bin .mod (.reg 30) (.reg 40)).eval w sA = some (t % k) := by
      simp [sA, Expr.eval, BinOp.eval, h30, r40, show t % k < 2 ^ w from
        lt_of_le_of_lt (Nat.mod_le _ _) (by omega)]
    let sB : State := { sA with mem := Function.update sA.mem (2 * c + 1) (t % k),
                                touched := sA.touch (2 * c + 1) }
    have e3 : (Expr.reg 45).eval w sB = some c := by simp [sB, sA, Expr.eval, h45]
    have eV : (RExpr.load (addR 35 30)).eval w sB = some (Apre H mc t) := by
      simp [sB, sA, addR, RExpr.eval, Expr.eval, BinOp.eval, r35, h30,
        show 6 * U + t < 2 ^ w by omega, hAcc]
    let sC : State := { sB with rmem := Function.update sB.rmem c (Apre H mc t),
                                touched := sB.touch c }
    have e4 : (Expr.bin .add (.reg 45) (.const 1)).eval w sC = some (c + 1) := by
      simp [sC, sB, sA, Expr.eval, BinOp.eval, h45, hw1, show c + 1 < 2 ^ w by omega]
    let sD : State := { sC with regs := Function.update sC.regs 45 (c + 1) }
    have hD30 : sD.regs 30 = t := by simp [sD, sC, sB, sA, h30]
    have h := X_seq (X_condT (w := w) (p := p) (ω := ω) (s := .seq (.store
        (.bin .mul (.const 2) (.reg 45)) (.bin .div (.reg 30) (.reg 40)))
        (.seq (.store (.bin .add (.bin .mul (.const 2) (.reg 45)) (.const 1))
            (.bin .mod (.reg 30) (.reg 40)))
          (.seq (.rstore (.reg 45) (.load (addR 35 30))) (incr 45)))) (t := .nop) eFl one_ne_zero
        (X_seq (X_store e1 ed) (X_seq (X_store (st := sA) e2 emod)
          (X_seq (X_rstore (st := sB) e3 eV) (X_assign (st := sC) (r := 45) e4)))))
      (X_assign (st := sD) (r := 30) (hinc sD hD30))
    refine X_fin h ?_ (by simp [Expr.size, RExpr.size, addR])
    refine ⟨rfl, by simp, by simp [sD, sC, sB, sA, hcs], fun r h0 h1 => by
      simp [sD, sC, sB, sA, h0, h1, hr r h0 h1], by simpa [sD, sC, sB, sA] using hrr,
      fun x hx => ?_, fun x hx => ?_, Function.update g c t, ?_, ?_, ?_, ?_⟩
    · simp only [sD, sC, sB, sA]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hm x hx
    · simp only [sD, sC, sB, sA]
      rw [Function.update_of_ne (by omega)]; exact hrm x hx
    · intro i hi
      rw [hcs] at hi
      by_cases hic : i = c
      · subst hic; simp [htF]
      · rw [Function.update_of_ne hic]
        obtain ⟨h1, h2⟩ := hg1 i (by omega)
        exact ⟨h1, by omega⟩
    · intro i hi i' hi' heq
      rw [hcs] at hi hi'
      by_cases hic : i = c <;> by_cases hic' : i' = c
      · rw [hic, hic']
      · rw [hic, Function.update_self, Function.update_of_ne hic'] at heq
        have := (hg1 i' (by omega)).2; omega
      · rw [hic', Function.update_self, Function.update_of_ne hic] at heq
        have := (hg1 i (by omega)).2; omega
      · rw [Function.update_of_ne hic, Function.update_of_ne hic'] at heq
        exact hg2 i (by omega) i' (by omega) heq
    · intro u hu hut
      rcases Nat.lt_succ_iff_lt_or_eq.1 hut with hut | rfl
      · obtain ⟨i, hi, rfl⟩ := hg3 u hu hut
        exact ⟨i, by omega, by rw [Function.update_of_ne (by omega)]⟩
      · exact ⟨c, by omega, by simp⟩
    · intro i hi
      rw [hcs] at hi
      simp only [sD, sC, sB, sA]
      by_cases hic : i = c
      · subst hic
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_self, Function.update_self]
      · obtain ⟨g1, g2, g3⟩ := hg4 i (by omega)
        have hlt : i < c := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne hic, g1]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne hic, g2]
        · rw [Function.update_of_ne hic, Function.update_of_ne hic, g3]
  · simp only [htF, ↓reduceIte] at eFl hcs
    have h := X_seq (X_condF (w := w) (p := p) (ω := ω) (s := .seq (.store
        (.bin .mul (.const 2) (.reg 45)) (.bin .div (.reg 30) (.reg 40)))
        (.seq (.store (.bin .add (.bin .mul (.const 2) (.reg 45)) (.const 1))
            (.bin .mod (.reg 30) (.reg 40)))
          (.seq (.rstore (.reg 45) (.load (addR 35 30))) (incr 45)))) eFl X_nop)
      (X_assign (r := 30) (hinc st h30))
    refine X_fin h ?_ (by simp [Expr.size, addR])
    refine ⟨rfl, by simp, by simp [h45, hcs], fun r h0 h1 => by simp [h0, hr r h0 h1],
      hrr, hm, hrm, g, fun i hi => ?_, fun i hi i' hi' => ?_, fun u hu hut => ?_,
      fun i hi => ?_⟩
    · rw [hcs] at hi; exact ⟨(hg1 i hi).1, by have := (hg1 i hi).2; omega⟩
    · rw [hcs] at hi hi'; exact hg2 i hi i' hi'
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hut with hut | rfl
      · obtain ⟨i, hi, hgi⟩ := hg3 u hu hut; exact ⟨i, by rw [hcs]; exact hi, hgi⟩
      · exact absurd hu htF
    · rw [hcs] at hi; exact hg4 i hi

/-! #### The whole aggregation -/

/-- The cost bound of the aggregation. -/
def aggCost (k mc : ℕ) : ℕ := 68 * (k * k) + 64 * mc + 60

/-- What the aggregation leaves: an enumeration `g` of the flagged table entries, written as the
edge array `(g i / k, g i % k)` with capacities `Apre (g i)`. -/
def AggPost {k mc : ℕ} (H : Multigraph (Fin k) (Fin mc)) (s0 st : State) : Prop :=
  ∃ m2 g, m2 ≤ mc ∧ Enum (Fpre H mc) m2 g ∧ st.regs 45 = m2 ∧
    (∀ i < m2, st.mem (2 * i) = g i / k ∧ st.mem (2 * i + 1) = g i % k ∧
      st.rmem i = Apre H mc (g i)) ∧
    (∀ r, (r < 30 ∨ 37 < r) → r ≠ 45 → st.regs r = s0.regs r) ∧ st.rregs = s0.rregs

theorem aggProg_T {U k mc : ℕ} (hok : AggOK w U k mc) {H : Multigraph (Fin k) (Fin mc)}
    (s0 : State) (h40 : s0.regs 40 = k) (h41 : s0.regs 41 = mc) (h44 : s0.regs 44 = U)
    (hd : HData H U s0) :
    Triple w p ω (· = s0) aggProg (fun o st => o = .normal ∧ AggPost H s0 st) (aggCost k mc) := by
  have hkk := hok.hkk; have hW := hok.hW; have hm2 := hok.hm
  have h1kk : 1 ≤ k * k := Nat.mul_pos hok.hk hok.hk
  have hw1 : 1 < 2 ^ w := by omega
  have hw0 : 0 < 2 ^ w := by omega
  -- set-up
  let s1 : State := { s0 with regs := Function.update (Function.update (Function.update
    (Function.update (Function.update s0.regs 33 (k * k)) 34 (5 * U)) 35 (6 * U)) 36 (7 * U)) 30 0 }
  have tS : Triple w p ω (· = s0) aggSetup (fun o x => o = .normal ∧ x = s1) 22 := by
    have e1 : (Expr.bin .mul (.reg 40) (.reg 40)).eval w s0 = some (k * k) := by
      simp [Expr.eval, BinOp.eval, h40, show k * k < 2 ^ w by omega]
    let a1 : State := { s0 with regs := Function.update s0.regs 33 (k * k) }
    have e2 : (Expr.bin .mul (.const 5) (.reg 44)).eval w a1 = some (5 * U) := by
      simp [a1, Expr.eval, BinOp.eval, h44, show (5 : ℕ) < 2 ^ w by omega,
        show 5 * U < 2 ^ w by omega]
    let a2 : State := { a1 with regs := Function.update a1.regs 34 (5 * U) }
    have e3 : (Expr.bin .mul (.const 6) (.reg 44)).eval w a2 = some (6 * U) := by
      simp [a2, a1, Expr.eval, BinOp.eval, h44, show (6 : ℕ) < 2 ^ w by omega,
        show 6 * U < 2 ^ w by omega]
    let a3 : State := { a2 with regs := Function.update a2.regs 35 (6 * U) }
    have e4 : (Expr.bin .mul (.const 7) (.reg 44)).eval w a3 = some (7 * U) := by
      simp [a3, a2, a1, Expr.eval, BinOp.eval, h44, show (7 : ℕ) < 2 ^ w by omega,
        show 7 * U < 2 ^ w by omega]
    let a4 : State := { a3 with regs := Function.update a3.regs 36 (7 * U) }
    have e5 : (Expr.const 0).eval w a4 = some 0 := by simp [Expr.eval, hw0]
    exact X_fin (X_seq (X_assign (w := w) (p := p) (ω := ω) (r := 33) e1)
      (X_seq (X_assign (st := a1) (r := 34) e2) (X_seq (X_assign (st := a2) (r := 35) e3)
        (X_seq (X_assign (st := a3) (r := 36) e4) (X_assign (st := a4) (r := 30) e5)))))
      ⟨rfl, rfl⟩ (by simp [Expr.size])
  have hS1 : SetRegs U k s1 := by
    refine ⟨by simp [s1], by simp [s1], by simp [s1], by simp [s1], by simp [s1, h40],
      by simp [s1, h44]⟩
  -- pass 0
  have tP0 := for_triple (w := w) (p := p) (ω := ω) (J := J0 U k s1) (r := 30) (rb := 33)
    (N := k * k) (b := 20) hw1 (fun t st h => ⟨h.1, (h.2.1 33 (by norm_num)).trans hS1.1⟩)
    (fun t ht => p0Body_T hok hS1 t ht)
  have hJ00 : J0 U k s1 0 s1 := ⟨by simp [s1], fun _ _ => rfl, rfl, fun _ _ => rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine triple_cost_mono (triple_seq (B₂ := k * k * (20 + 4) + 4 +
      (2 + (mc * (60 + 4) + 4 + (2 + (2 + (k * k * (40 + 4) + 4) + 1) + 1) + 1) + 1) + 1) tS
    (triple_seq (B₁ := k * k * (20 + 4) + 4) (triple_conseq tP0 (fun st h => h ▸ hJ00)
    (fun o st h => h) le_rfl) ?_)) (by unfold aggCost; nlinarith)
  refine lift fun st0' h0 => ?_
  obtain ⟨g30, gr, grr, gm, gmF, grm, grR⟩ := h0
  -- reset `t`
  let s2 : State := { st0' with regs := Function.update st0'.regs 30 0 }
  have tR : Triple w p ω (· = st0') (.assign 30 (.const 0)) (fun o x => o = .normal ∧ x = s2) 2 :=
    X_assign (by simp [Expr.eval, hw0])
  have hS2 : SetRegs U k s2 := by
    obtain ⟨a, b, c, d, e, f⟩ := hS1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s2, gr _ (by norm_num : (33:ℕ) ≠ 30), gr _
      (by norm_num : (34:ℕ) ≠ 30), gr _ (by norm_num : (35:ℕ) ≠ 30), gr _ (by norm_num : (36:ℕ) ≠ 30),
      gr _ (by norm_num : (40:ℕ) ≠ 30), gr _ (by norm_num : (44:ℕ) ≠ 30), a, b, c, d, e, f]
  have hD2 : HData H U s2 := by
    intro e
    obtain ⟨d1, d2, d3⟩ := hd e
    have := e.2
    refine ⟨?_, ?_, ?_⟩
    · simp only [s2]; rw [gm _ (by omega)]; exact d1
    · simp only [s2]; rw [gm _ (by omega)]; exact d2
    · simp only [s2]; rw [grm _ (by omega)]; exact d3
  have hJ10 : J1 H U s2 0 s2 := by
    refine ⟨by simp [s2], fun _ _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun t ht => ?_,
      fun _ _ => rfl, fun t ht => ?_⟩
    · simp only [s2, Fpre_zero, notMem_empty, ↓reduceIte]; exact gmF t ht
    · simp only [s2, Apre_zero]; exact grR t ht
  have h41' : s2.regs 41 = mc := by simp [s2, gr 41 (by norm_num), s1, h41]
  have tP1 := for_triple (w := w) (p := p) (ω := ω) (J := J1 H U s2) (r := 30) (rb := 41)
    (N := mc) (b := 60) hw1
    (fun j st h => ⟨h.1, (h.2.1 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      h41'⟩) (fun j hj => p1Body_T hok hS2 hD2 j hj)
  refine triple_seq tR (triple_seq (B₁ := mc * (60 + 4) + 4) (triple_conseq tP1
    (fun st h => h ▸ hJ10) (fun o st h => h) le_rfl) ?_)
  refine lift fun st1' h1 => ?_
  obtain ⟨q30, qr, qrr, qm, qmF, qrm, qrR⟩ := h1
  -- reset `t` and `j₂`
  let s3a : State := { st1' with regs := Function.update st1'.regs 30 0 }
  let s3 : State := { s3a with regs := Function.update s3a.regs 45 0 }
  have tA : Triple w p ω (· = st1') (.assign 30 (.const 0)) (fun o x => o = .normal ∧ x = s3a) 2 :=
    X_assign (by simp [Expr.eval, hw0])
  have tB : Triple w p ω (· = s3a) (.assign 45 (.const 0)) (fun o x => o = .normal ∧ x = s3) 2 :=
    X_assign (by simp [Expr.eval, hw0])
  have hregs3 : ∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 37 → r ≠ 45 → s3.regs r = s2.regs r := by
    intro r a b c d e; simp [s3, s3a, a, e, qr r a b c d]
  have hS3 : SetRegs U k s3 := by
    obtain ⟨a, b, c, d, e, f⟩ := hS2
    exact ⟨(hregs3 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans a,
      (hregs3 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans b,
      (hregs3 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans c,
      (hregs3 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans d,
      (hregs3 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans e,
      (hregs3 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans f⟩
  have hT3 : Table H U s3 := ⟨fun t ht => by simp only [s3, s3a]; exact qmF t ht,
    fun t ht => by simp only [s3, s3a]; exact qrR t ht⟩
  have hJ20 : J2 H s3 0 s3 := by
    refine ⟨by simp [s3, s3a], by simp [s3, cnt], fun _ _ _ => rfl, rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ => 0, ?_, ?_, ?_, ?_⟩ <;> simp [cnt]
  have h33 : s3.regs 33 = k * k := hS3.1
  have tP2 := for_triple (w := w) (p := p) (ω := ω) (J := J2 H s3) (r := 30) (rb := 33)
    (N := k * k) (b := 40) hw1 (fun t st h => ⟨h.1, (h.2.2.1 33 (by norm_num)
      (by norm_num)).trans h33⟩) (fun t ht => p2Body_T hok hS3 hT3 t ht)
  refine triple_seq tA (triple_seq tB (triple_conseq tP2 (fun st h => h ▸ hJ20) ?_ le_rfl))
  rintro o st ⟨ho, z30, z45, zr, zrr, zm, zrm, g, zg1, zg2, zg3, zg4⟩
  have hcard : cnt (Fpre H mc) (k * k) = (Fpre H mc).card := by
    unfold cnt; congr 1
    exact filter_true_of_mem fun u hu => (mem_Fpre_full H hu).1
  rw [hcard] at z45 zg1 zg2 zg3 zg4
  refine ⟨ho, (Fpre H mc).card, g, card_Fpre_le, ⟨fun i hi => (zg1 i hi).1, zg2,
    fun u hu => zg3 u hu (mem_Fpre_full H hu).1⟩, z45, zg4, fun r hr hr45 => ?_, ?_⟩
  · have hr30 : r ≠ 30 := by omega
    rw [zr r hr30 hr45, hregs3 r hr30 (by omega) (by omega) (by omega) hr45]
    simp only [s2]
    rw [Function.update_of_ne hr30, gr r hr30]
    simp only [s1]
    rw [Function.update_of_ne hr30, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  · rw [zrr]; simp only [s3, s3a]; rw [qrr]; simp only [s2]; rw [grr]

end AggProg

/-! ### A loop rule with a decreasing measure -/

section While

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **While rule.** `I μ` is an invariant indexed by a measure `μ`; each run of the body from a
state with nonzero guard reaches the invariant with a strictly smaller measure. The loop runs at
most `μ` times. -/
theorem triple_while {I : ℕ → State → Prop} {e : Expr} {body : Stmt} {b : ℕ}
    (hev : ∀ μ st, I μ st → ∃ v, e.eval w st = some v)
    (hbody : ∀ μ st, I μ st → (∃ v, e.eval w st = some v ∧ v ≠ 0) →
      Triple w p ω (· = st) body (fun o st' => o = .normal ∧ ∃ μ' < μ, I μ' st') b) :
    ∀ μ, Triple w p ω (I μ) (.loop e body)
      (fun o st => o = .normal ∧ ∃ μ', I μ' st ∧ e.eval w st = some 0)
      (μ * (b + e.size + 1) + e.size + 1) := by
  intro μ
  induction μ using Nat.strong_induction_on with
  | _ μ ih =>
    intro st hI
    obtain ⟨v, hv⟩ := hev μ st hI
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨1, .normal, st, e.size + 1, exec_loop_exit hv, ⟨rfl, μ, hI, hv⟩, by omega⟩
    · obtain ⟨n₁, o₁, st₁, c₁, he₁, ⟨rfl, μ', hμ', hI₁⟩, hc₁⟩ :=
        hbody μ st hI ⟨v, hv, hv0⟩ st rfl
      obtain ⟨n₂, o₂, st₂, c₂, he₂, hQ, hc₂⟩ := ih μ' hμ' st₁ hI₁
      refine ⟨max n₁ n₂ + 1, o₂, st₂, e.size + c₁ + c₂ + 1,
        exec_loop_iter hv hv0 (exec_mono (le_max_left _ _) he₁)
          (exec_mono (le_max_right _ _) he₂), hQ, ?_⟩
      have : μ' * (b + e.size + 1) + (b + e.size + 1) ≤ μ * (b + e.size + 1) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hμ'
      omega

end While

/-! ### Setting the registers of `matulaStep` -/

section Setup

open MAOrd (X_assign X_store X_rstore X_seq X_condT X_condF X_nop X_fin incr)
open Boruvka (lift for_triple)

/-- `c · U` (`U` in register `44`). -/
def mulU (c : ℕ) : Expr := .bin .mul (.const c) (.reg 44)

/-- Set the registers `matulaStep` reads: `n, m` (registers `0, 1, 20, 21`, from `40, 45`) and the
bases `VB = KB = U`, `OB = AB = 2U`, `LB = Bb = 4U`, `DB = Co = 5U`, `Bc = 6U`, `A = 3U`. -/
def setupM : Stmt :=
  .seq (.assign 0 (.reg 40))
    (.seq (.assign 1 (.reg 45))
    (.seq (.assign 20 (.reg 40))
    (.seq (.assign 21 (.reg 45))
    (.seq (.assign 10 (.reg 44))
    (.seq (.assign 11 (mulU 2))
    (.seq (.assign 12 (.reg 44))
    (.seq (.assign 13 (mulU 2))
    (.seq (.assign 14 (mulU 4))
    (.seq (.assign 15 (mulU 5))
    (.seq (.assign 22 (mulU 6))
    (.seq (.assign 23 (mulU 4))
    (.seq (.assign 24 (mulU 5))
    (.assign 25 (mulU 3))))))))))))))

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The register values after `setupM`. -/
def MRegs (U k m2 : ℕ) (st : State) : Prop :=
  st.regs 0 = k ∧ st.regs 1 = m2 ∧ st.regs 20 = k ∧ st.regs 21 = m2 ∧ st.regs 10 = U ∧
    st.regs 11 = 2 * U ∧ st.regs 12 = U ∧ st.regs 13 = 2 * U ∧ st.regs 14 = 4 * U ∧
    st.regs 15 = 5 * U ∧ st.regs 22 = 6 * U ∧ st.regs 23 = 4 * U ∧ st.regs 24 = 5 * U ∧
    st.regs 25 = 3 * U

set_option linter.unusedSimpArgs false in
theorem setupM_T {U k m2 : ℕ} (hW : 8 * U < 2 ^ w) (hU : 1 ≤ U) (st : State)
    (h40 : st.regs 40 = k) (h44 : st.regs 44 = U) (h45 : st.regs 45 = m2) :
    Triple w p ω (· = st) setupM (fun o st' => o = .normal ∧ MRegs U k m2 st' ∧
      st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ st'.rregs = st.rregs ∧
      ∀ r, 26 ≤ r → st'.regs r = st.regs r) 80 := by
  have hb2 : (2 : ℕ) < 2 ^ w := by omega
  have hb3 : (3 : ℕ) < 2 ^ w := by omega
  have hb4 : (4 : ℕ) < 2 ^ w := by omega
  have hb5 : (5 : ℕ) < 2 ^ w := by omega
  have hb6 : (6 : ℕ) < 2 ^ w := by omega
  have hc2 : 2 * U < 2 ^ w := by omega
  have hc3 : 3 * U < 2 ^ w := by omega
  have hc4 : 4 * U < 2 ^ w := by omega
  have hc5 : 5 * U < 2 ^ w := by omega
  have hc6 : 6 * U < 2 ^ w := by omega
  have hw0 : 0 < 2 ^ w := by omega
  have e0 : (Expr.reg 40).eval w st = some (k) := by
    simp [mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q0 : State := { st with regs := Function.update st.regs 0 (k) }
  have e1 : (Expr.reg 45).eval w q0 = some (m2) := by
    simp [q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q1 : State := { q0 with regs := Function.update q0.regs 1 (m2) }
  have e2 : (Expr.reg 40).eval w q1 = some (k) := by
    simp [q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q2 : State := { q1 with regs := Function.update q1.regs 20 (k) }
  have e3 : (Expr.reg 45).eval w q2 = some (m2) := by
    simp [q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q3 : State := { q2 with regs := Function.update q2.regs 21 (m2) }
  have e4 : (Expr.reg 44).eval w q3 = some (U) := by
    simp [q3, q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q4 : State := { q3 with regs := Function.update q3.regs 10 (U) }
  have e5 : (mulU 2).eval w q4 = some (2 * U) := by
    simp [q4, q3, q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q5 : State := { q4 with regs := Function.update q4.regs 11 (2 * U) }
  have e6 : (Expr.reg 44).eval w q5 = some (U) := by
    simp [q5, q4, q3, q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q6 : State := { q5 with regs := Function.update q5.regs 12 (U) }
  have e7 : (mulU 2).eval w q6 = some (2 * U) := by
    simp [q6, q5, q4, q3, q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q7 : State := { q6 with regs := Function.update q6.regs 13 (2 * U) }
  have e8 : (mulU 4).eval w q7 = some (4 * U) := by
    simp [q7, q6, q5, q4, q3, q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q8 : State := { q7 with regs := Function.update q7.regs 14 (4 * U) }
  have e9 : (mulU 5).eval w q8 = some (5 * U) := by
    simp [q8, q7, q6, q5, q4, q3, q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q9 : State := { q8 with regs := Function.update q8.regs 15 (5 * U) }
  have e10 : (mulU 6).eval w q9 = some (6 * U) := by
    simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q10 : State := { q9 with regs := Function.update q9.regs 22 (6 * U) }
  have e11 : (mulU 4).eval w q10 = some (4 * U) := by
    simp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q11 : State := { q10 with regs := Function.update q10.regs 23 (4 * U) }
  have e12 : (mulU 5).eval w q11 = some (5 * U) := by
    simp [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q12 : State := { q11 with regs := Function.update q11.regs 24 (5 * U) }
  have e13 : (mulU 3).eval w q12 = some (3 * U) := by
    simp [q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, mulU, Expr.eval, BinOp.eval, h40, h44, h45, hb2, hb3, hb4, hb5, hb6, hc2, hc3, hc4, hc5, hc6]
  let q13 : State := { q12 with regs := Function.update q12.regs 25 (3 * U) }
  have h := (X_seq (X_assign (w := w) (p := p) (ω := ω) (st := st) (r := 0) e0)
    (X_seq (X_assign (st := q0) (r := 1) e1)
    (X_seq (X_assign (st := q1) (r := 20) e2)
    (X_seq (X_assign (st := q2) (r := 21) e3)
    (X_seq (X_assign (st := q3) (r := 10) e4)
    (X_seq (X_assign (st := q4) (r := 11) e5)
    (X_seq (X_assign (st := q5) (r := 12) e6)
    (X_seq (X_assign (st := q6) (r := 13) e7)
    (X_seq (X_assign (st := q7) (r := 14) e8)
    (X_seq (X_assign (st := q8) (r := 15) e9)
    (X_seq (X_assign (st := q9) (r := 22) e10)
    (X_seq (X_assign (st := q10) (r := 23) e11)
    (X_seq (X_assign (st := q11) (r := 24) e12)
    (X_assign (st := q12) (r := 25) e13))))))))))))))
  refine X_fin h ?_ (by simp [Expr.size, mulU])
  refine ⟨rfl, ?_, by simp [q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0], by simp [q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0], by simp [q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0],
    fun r hr => ?_⟩
  · simp [MRegs, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0]
  · simp only [q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0]
    repeat rw [Function.update_of_ne (by omega)]

end Setup

/-! ### One level of Matula's algorithm with frames -/

section MStep

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The MA layout used at every level. -/
def layU (U : ℕ) : MAOrd.Lay := ⟨U, 2 * U, U, 2 * U, 4 * U⟩

/-- The cost of one machine level on `k` vertices and `m₂` edges. -/
def costM (k m2 : ℕ) : ℕ := k * (k * 44 + m2 * 94 + 52) + 450 * k + 1100 * m2 + 200

/-- What one level leaves behind, besides the frames. -/
def MOut {k m2 : ℕ} (A : Multigraph (Fin k) (Fin m2)) (U : ℕ) (st : State) : Prop :=
  ∃ (ord : Fin k → ℕ) (δ : ℝ), Function.Injective ord ∧ MAOrder A ord ∧ IsMinDeg A δ ∧
    st.rregs 0 = δ ∧ FinalM k m2 (6 * U) (5 * U) A δ ord st

theorem mstep_T {U k m2 : ℕ} (hk : 0 < k) (hU : 3 * k + 4 * m2 + 2 ≤ U) (hW : 8 * U < 2 ^ w)
    (A : Multigraph (Fin k) (Fin m2)) (hs : Simple A)
    (hloop : ∀ e : Fin m2, (A.ends e).1 ≠ (A.ends e).2) (st0 : State) (hR : MRegs U k m2 st0)
    (hd : MAOrd.Data A st0) :
    Triple w p ω (· = st0) matulaStep (fun o st => o = .normal ∧ MOut A U st ∧
      (∀ x, x < U → st.rmem x = st0.rmem x) ∧ (∀ r, 30 ≤ r → st.regs r = st0.regs r) ∧
      ∀ r, 5 ≤ r → st.rregs r = st0.rregs r) (costM k m2) := by
  obtain ⟨r0, r1, r20, r21, r10, r11, r12, r13, r14, r15, r22, r23, r24, r25⟩ := hR
  have hok : (layU U).ok k m2 w := by
    simp only [MAOrd.Lay.ok, layU]; omega
  have hD : MAOrd.DOk k m2 (5 * U) w := by simp only [MAOrd.DOk]; omega
  have hLD : (layU U).LB + m2 ≤ 5 * U := by simp only [layU]; omega
  have hBL : Boruvka.Lay w k m2 (6 * U) (layU U).LB (5 * U) (3 * U) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [layU]) <;> omega
  have t := matulaStep_triple (p := p) (ω := ω) A (layU U) hok hD hLD hBL hs hloop
  have t' : Triple w p ω (· = st0) matulaStep _ _ :=
    triple_conseq t (fun st h => h ▸ ⟨⟨r0, r1, r10, r11, r12, r13, r14⟩, r15,
      ⟨r20, r21, r22, r23, r24, r25⟩, hd⟩) (fun o st h => h) le_rfl
  have tF := MatulaStep.triple_frame st0 t' (fun st => (∀ x, x < U → st.rmem x = st0.rmem x) ∧
      (∀ r, 30 ≤ r → st.regs r = st0.regs r) ∧ ∀ r, 5 ≤ r → st.rregs r = st0.rregs r)
    (fun N o st' c he => ⟨matulaStep_rmem U N st0 o st' c he (by
        rintro r (rfl | rfl | rfl | rfl) <;> omega),
      fun r hr => regs_frame r N _ st0 o st' c he (matulaStep_not_writes r hr),
      fun r hr => rregs_frame r N _ st0 o st' c he (matulaStep_no_rassign r hr)⟩)
  refine triple_conseq tF (fun st h => h) ?_ (by unfold costM; omega)
  rintro o st ⟨⟨ho, ord, δ, hinj, hMA, hδ, h0, hF⟩, hf⟩
  exact ⟨ho, ⟨ord, δ, hinj, hMA, hδ, h0, hF⟩, hf⟩

end MStep

/-! ### After a level: update the running minimum -/

section Post

open MAOrd (X_assign X_store X_rstore X_seq X_condT X_condF X_nop X_fin incr)

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Real register `r` set to `v`. -/
def withR (st : State) (r : ℕ) (v : ℝ) : State := { st with rregs := Function.update st.rregs r v }

theorem X_rassign' {st : State} {r : ℕ} {e : RExpr} {v : ℝ} (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.rassign r e)
      (fun o st' => o = .normal ∧ st' = { st with rregs := Function.update st.rregs r v })
      (e.size + 1) :=
  triple_conseq (triple_rassign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

/-- `r := Val fl r δ` (real register `10`; `fl` in register `42`, `δ` in real register `0`). -/
def updR : Stmt :=
  .cond (.reg 42) (.cond (.rlt (.reg 0) (.reg 10)) (.rassign 10 (.reg 0)) .nop)
    (.rassign 10 (.reg 0))

/-- `res := Val fl r 0` (real register `11`). -/
def zeroRes : Stmt :=
  .cond (.reg 42) (.cond (.rlt .zero (.reg 10)) (.rassign 11 .zero) (.rassign 11 (.reg 10)))
    (.rassign 11 .zero)

/-- After a level: if `δ > 0`, update the running minimum, set the flag, and move to the
contracted graph (`k := c`, `mc := m₂`); if `δ = 0`, the answer is `Val fl r 0`. -/
def postS : Stmt :=
  .cond (.rlt .zero (.reg 0))
    (.seq updR (.seq (.assign 42 (.const 1)) (.seq (.assign 40 (.reg 5)) (.assign 41 (.reg 45)))))
    (.seq zeroRes (.assign 43 (.const 1)))

theorem updR_T {st : State} (hw : 0 < w) :
    Triple w p ω (· = st) updR (fun o x => o = .normal ∧
      x = withR st 10 (Val (st.regs 42) (st.rregs 10) (st.rregs 0))) 8 := by
  by_cases hfl : st.regs 42 = 0
  · have e : (Expr.reg 42).eval w st = some 0 := by simp [Expr.eval, hfl]
    refine X_fin (X_condF e (X_rassign' (r := 10) (e := .reg 0) (v := st.rregs 0)
      (by simp [RExpr.eval]))) ?_ (by simp [Expr.size, RExpr.size])
    exact ⟨rfl, by simp [withR, Val, hfl]⟩
  · have e : (Expr.reg 42).eval w st = some (st.regs 42) := by simp [Expr.eval]
    by_cases hlt : st.rregs 0 < st.rregs 10
    · have e2 : (Expr.rlt (.reg 0) (.reg 10)).eval w st = some 1 := by
        simp [Expr.eval, RExpr.eval, hlt, hw]
      refine X_fin (X_condT e hfl (X_condT e2 one_ne_zero (X_rassign' (r := 10) (e := .reg 0)
        (v := st.rregs 0) (by simp [RExpr.eval])))) ?_ (by simp [Expr.size, RExpr.size])
      refine ⟨rfl, ?_⟩
      simp only [withR, Val, hfl, ↓reduceIte]; rw [← ite_lt_eq_min]; simp [hlt]
    · have e2 : (Expr.rlt (.reg 0) (.reg 10)).eval w st = some 0 := by
        simp [Expr.eval, RExpr.eval, hlt, hw]
      refine X_fin (X_condT e hfl (X_condF e2 X_nop)) ?_ (by simp [Expr.size, RExpr.size])
      refine ⟨rfl, ?_⟩
      simp only [withR, Val, hfl, ↓reduceIte]; rw [← ite_lt_eq_min]; simp [hlt]

theorem zeroRes_T {st : State} (hw : 0 < w) :
    Triple w p ω (· = st) zeroRes (fun o x => o = .normal ∧
      x = withR st 11 (Val (st.regs 42) (st.rregs 10) 0)) 8 := by
  by_cases hfl : st.regs 42 = 0
  · have e : (Expr.reg 42).eval w st = some 0 := by simp [Expr.eval, hfl]
    refine X_fin (X_condF e (X_rassign' (r := 11) (e := .zero) (v := 0)
      (by simp [RExpr.eval]))) ?_ (by simp [Expr.size, RExpr.size])
    exact ⟨rfl, by simp [withR, Val, hfl]⟩
  · have e : (Expr.reg 42).eval w st = some (st.regs 42) := by simp [Expr.eval]
    by_cases hlt : (0 : ℝ) < st.rregs 10
    · have e2 : (Expr.rlt .zero (.reg 10)).eval w st = some 1 := by
        simp [Expr.eval, RExpr.eval, hlt, hw]
      refine X_fin (X_condT e hfl (X_condT e2 one_ne_zero (X_rassign' (r := 11) (e := .zero)
        (v := 0) (by simp [RExpr.eval])))) ?_ (by simp [Expr.size, RExpr.size])
      refine ⟨rfl, ?_⟩
      simp only [withR, Val, hfl, ↓reduceIte]; rw [← ite_lt_eq_min]; simp [hlt]
    · have e2 : (Expr.rlt .zero (.reg 10)).eval w st = some 0 := by
        simp [Expr.eval, RExpr.eval, hlt, hw]
      refine X_fin (X_condT e hfl (X_condF e2 (X_rassign' (r := 11) (e := .reg 10)
        (v := st.rregs 10) (by simp [RExpr.eval])))) ?_ (by simp [Expr.size, RExpr.size])
      refine ⟨rfl, ?_⟩
      simp only [withR, Val, hfl, ↓reduceIte]; rw [← ite_lt_eq_min]; simp [hlt]

end Post

/-! ### The full recursion -/

section Main

open MAOrd (X_assign X_store X_rstore X_seq X_condT X_condF X_nop X_fin incr)
open Boruvka (lift)

/-- One round: aggregate the current graph, set the registers, run one level, update. -/
def bodyF : Stmt := .seq aggProg (.seq setupM (.seq matulaStep postS))

/-- Continue while at least two vertices are left and no isolated vertex was found. -/
def guardF : Expr := .bin .mul (.bin .lt (.const 1) (.reg 40)) (.bin .eq (.reg 43) (.const 0))

/-- The answer: real register `11` (already set if an isolated vertex was found, else `r`). -/
def finalS : Stmt := .cond (.reg 43) .nop (.rassign 11 (.reg 10))

/-- **Matula's 3-approximation on the machine.** -/
def matulaFull : Stmt := .seq (.loop guardF bodyF) finalS

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- The loop invariant with measure `μ`: either still running on a current graph `H` with `μ`
vertices (`RInv`), or finished (register `43 = 1`) with the answer in real register `11`. -/
def MI (U μ : ℕ) (st : State) : Prop :=
  st.regs 44 = U ∧
    ((st.regs 43 = 0 ∧ ∃ k mc, ∃ H : Multigraph (Fin k) (Fin mc), st.regs 40 = k ∧ 0 < k ∧
        k ≤ n ∧ st.regs 41 = mc ∧ mc ≤ m ∧ HData H U st ∧
        RInv G (st.regs 42) (st.rregs 10) H ∧ μ = k) ∨
      (st.regs 43 = 1 ∧ μ = 0 ∧ Guar G (st.rregs 11)))

/-- The cost bound of one round. -/
def roundCost (n m : ℕ) : ℕ := aggCost n m + costM n m + 110

lemma aggData {k mc : ℕ} {H : Multigraph (Fin k) (Fin mc)} (hk : 0 < k) {m2 : ℕ} {g : ℕ → ℕ}
    (hg : Enum (Fpre H mc) m2 g) {st : State}
    (hw : ∀ i < m2, st.mem (2 * i) = g i / k ∧ st.mem (2 * i + 1) = g i % k ∧
      st.rmem i = Apre H mc (g i)) : MAOrd.Data (aggG H hk m2 g) st := by
  refine ⟨fun j => ?_, fun j => (hw j j.2).2.2⟩
  obtain ⟨h1, -⟩ := enum_props hg j
  have hd : g j / k < k := Nat.div_lt_of_lt_mul h1
  obtain ⟨a, b, -⟩ := hw j j.2
  refine ⟨?_, ?_⟩
  · rw [a]; simp [aggG, finK, Nat.mod_eq_of_lt hd]
  · rw [b]; simp [aggG, finK]

lemma guard_eval (st : State) (hw1 : 1 < 2 ^ w) :
    guardF.eval w st = some (if 1 < st.regs 40 ∧ st.regs 43 = 0 then 1 else 0) := by
  by_cases h1 : 1 < st.regs 40 <;> by_cases h2 : st.regs 43 = 0 <;>
    simp [guardF, Expr.eval, BinOp.eval, h1, h2, hw1, show (0 : ℕ) < 2 ^ w by omega]

theorem bodyF_T {U : ℕ} (hU : n * n + 3 * n + 4 * m + 2 ≤ U) (hW : 8 * U < 2 ^ w) (μ : ℕ) (st : State)
    (hI : MI G U μ st) (hg : ∃ v, guardF.eval w st = some v ∧ v ≠ 0) :
    Triple w p ω (· = st) bodyF (fun o st' => o = .normal ∧ ∃ μ' < μ, MI G U μ' st')
      (roundCost n m) := by
  obtain ⟨h44, hc⟩ := hI
  have hU1 : 1 ≤ U := by omega
  have hw1 : 1 < 2 ^ w := by omega
  rcases hc with ⟨h43, k, mc, H, h40, hk0, hkn, h41, hmc, hd, hinv, hμ⟩ | ⟨h43, -, -⟩
  swap
  · exfalso
    obtain ⟨v, hv, hv0⟩ := hg
    rw [guard_eval st hw1, h43] at hv
    simp at hv; exact hv0 hv.symm
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hW; omega
    · exact h
  have hk1 : 1 < k := by
    obtain ⟨v, hv, hv0⟩ := hg
    by_contra hk
    rw [guard_eval st hw1, h40] at hv
    simp [hk] at hv; exact hv0 hv.symm
  have hkk : k * k ≤ n * n := Nat.mul_le_mul hkn hkn
  have hok : AggOK w U k mc := ⟨hk0, by omega, by omega, hW⟩
  have tA := aggProg_T (p := p) (ω := ω) hok st h40 h41 h44 hd
  refine triple_cost_mono (triple_seq (B₂ := 80 + (costM n m + 22 + 1) + 1) tA ?_) ?_
  swap
  · have : aggCost k mc ≤ aggCost n m := by unfold aggCost; nlinarith
    unfold roundCost; omega
  refine lift fun st1 hA => ?_
  obtain ⟨m2, g, hm2, hg', z45, zw, zr, zrr⟩ := hA
  set A := aggG H hk0 m2 g with hAdef
  have hAd : MAOrd.Data A st1 := aggData hk0 hg' zw
  have hAs : Simple A := aggG_simple hg'
  have hAl : ∀ e : Fin m2, (A.ends e).1 ≠ (A.ends e).2 := aggG_loopless hg'
  have hAc : ∀ S, A.cutCap S = H.cutCap S := aggG_cut hg'
  have s40 : st1.regs 40 = k := (zr 40 (by omega) (by omega)).trans h40
  have s41 : st1.regs 41 = mc := (zr 41 (by omega) (by omega)).trans h41
  have s42 : st1.regs 42 = st.regs 42 := zr 42 (by omega) (by omega)
  have s43 : st1.regs 43 = 0 := (zr 43 (by omega) (by omega)).trans h43
  have s44 : st1.regs 44 = U := (zr 44 (by omega) (by omega)).trans h44
  have tS := setupM_T (p := p) (ω := ω) hW hU1 st1 s40 s44 z45
  refine triple_seq tS ?_
  refine lift fun st2 hS => ?_
  obtain ⟨hMR, m2e, m2r, m2rr, m2g⟩ := hS
  have hAd2 : MAOrd.Data A st2 := by rw [MAOrd.Data, m2e, m2r]; exact hAd
  have tM := mstep_T (p := p) (ω := ω) hk0 (by nlinarith) hW A hAs hAl st2 hMR hAd2
  refine triple_seq (B₁ := costM n m) (triple_cost_mono tM (by
    unfold costM; have : m2 ≤ m := by omega
    have h1 : k * (k * 44 + m2 * 94 + 52) ≤ n * (n * 44 + m * 94 + 52) := by
      apply Nat.mul_le_mul hkn; nlinarith
    omega)) ?_
  refine lift fun st3 hM => ?_
  obtain ⟨⟨ord, δ, hinj, hMA, hδ, h0, c, π, h5, hlab, hsur, hfib, hout⟩, fr, fg, frr⟩ := hM
  -- register values at `st3`
  have t40 : st3.regs 40 = k := by rw [fg 40 (by omega), m2g 40 (by omega), s40]
  have t42 : st3.regs 42 = st.regs 42 := by rw [fg 42 (by omega), m2g 42 (by omega), s42]
  have t43 : st3.regs 43 = 0 := by rw [fg 43 (by omega), m2g 43 (by omega), s43]
  have t44 : st3.regs 44 = U := by rw [fg 44 (by omega), m2g 44 (by omega), s44]
  have t45 : st3.regs 45 = m2 := by rw [fg 45 (by omega), m2g 45 (by omega), z45]
  have t10 : st3.rregs 10 = st.rregs 10 := by rw [frr 10 (by omega), m2rr, zrr]
  have tcap : ∀ e : Fin m2, st3.rmem e = A.cap e := by
    intro e
    rw [fr e (by have := e.2; omega), m2r]
    exact (hAd.2 e)
  have hk' : 1 < Fintype.card (Fin k) := by simpa using hk1
  by_cases hpos : 0 < δ
  · -- `δ > 0`: update and contract
    obtain ⟨hcn, hlev⟩ := matulaStep_level A hinj hMA hδ hAs hAl hsur hfib hpos hk1
    have hinv' := rinv_step hinv hk1 A hAc (δ := δ) (c := c) (π := π) hlev
    have e1 : (Expr.rlt .zero (.reg 0)).eval w st3 = some 1 := by
      simp [Expr.eval, RExpr.eval, h0, hpos, hw0]
    let sA := withR st3 10 (Val (st3.regs 42) (st3.rregs 10) (st3.rregs 0))
    let sB : State := { sA with regs := Function.update sA.regs 42 1 }
    let sC : State := { sB with regs := Function.update sB.regs 40 c }
    let sD : State := { sC with regs := Function.update sC.regs 41 m2 }
    have h := X_condT (s := .seq updR (.seq (.assign 42 (.const 1)) (.seq (.assign 40 (.reg 5))
        (.assign 41 (.reg 45))))) (t := .seq zeroRes (.assign 43 (.const 1))) e1 one_ne_zero
      (X_seq (updR_T (w := w) (p := p) (ω := ω) (st := st3) hw0)
        (X_seq (X_assign (st := sA) (r := 42) (v := 1) (by simp [Expr.eval, hw0.ne']))
          (X_seq (X_assign (st := sB) (r := 40) (v := c) (by simp [sB, sA, withR, Expr.eval, h5]))
            (X_assign (st := sC) (r := 41) (v := m2)
              (by simp [sC, sB, sA, withR, Expr.eval, t45])))))
    refine X_fin h ⟨rfl, c, by omega, ?_⟩ (by simp [Expr.size, RExpr.size])
    refine ⟨by simp [sC, sB, sA, withR, t44], Or.inl ⟨by simp [sC, sB, sA, withR, t43],
      c, m2, A.quotient π, by simp [sC, sB, sA, withR], ?_, by omega,
      by simp [sC, sB, sA, withR], by omega, ?_, ?_, rfl⟩⟩
    · obtain ⟨x, -⟩ := hsur (π ⟨0, hk0⟩); exact Nat.lt_of_le_of_lt (Nat.zero_le _) (π ⟨0, hk0⟩).2
    · intro e
      have he := hout e
      refine ⟨?_, ?_, ?_⟩
      · simp only [sC, sB, sA, withR]; exact he.1
      · simp only [sC, sB, sA, withR]; exact he.2
      · simp only [sC, sB, sA, withR]; rw [tcap e]; rfl
    · have e42 : sD.regs 42 = 1 := by simp [sD, sC, sB, sA, withR]
      have e10 : sD.rregs 10 = Val (st.regs 42) (st.rregs 10) δ := by
        simp [sD, sC, sB, sA, withR, t42, t10, h0]
      exact e42 ▸ e10 ▸ hinv'
  · -- `δ = 0`: an isolated vertex
    have hδ0 : δ = 0 := by
      obtain ⟨⟨v, hv⟩, -⟩ := hδ
      have := A.cutCap_nonneg {v}; rw [hv] at this; push Not at hpos; linarith
    subst hδ0
    have hG := rinv_zero hinv hk1 A hAc hδ
    have e1 : (Expr.rlt .zero (.reg 0)).eval w st3 = some 0 := by
      simp [Expr.eval, RExpr.eval, h0, hw0]
    let sA := withR st3 11 (Val (st3.regs 42) (st3.rregs 10) 0)
    have h := X_condF (s := .seq updR (.seq (.assign 42 (.const 1)) (.seq (.assign 40 (.reg 5))
        (.assign 41 (.reg 45))))) (t := .seq zeroRes (.assign 43 (.const 1))) e1
      (X_seq (zeroRes_T (w := w) (p := p) (ω := ω) (st := st3) hw0)
        (X_assign (st := sA) (r := 43) (v := 1) (by simp [Expr.eval, hw0.ne'])))
    refine X_fin h ⟨rfl, 0, by omega, ?_⟩ (by simp [Expr.size, RExpr.size])
    refine ⟨by simp [sA, withR, t44], Or.inr ⟨by simp [sA, withR], rfl, ?_⟩⟩
    have : ({ sA with regs := Function.update sA.regs 43 1 } : State).rregs 11 =
        Val (st.regs 42) (st.rregs 10) 0 := by simp [sA, withR, t42, t10]
    rw [this]; exact hG

/-- The total cost bound: at most `n` rounds. -/
def fullCost (n m : ℕ) : ℕ := n * (roundCost n m + 8) + 13

/-- **Matula's recursion on the machine.** Input: the graph `G` (edge `e`'s ends at word addresses
`5U + 2e, 5U + 2e + 1`, its capacity at real address `e`), `n` and `m` in registers `40, 41`,
`0` in registers `42, 43`, the unit `U` in register `44`. If `n ≥ 2`,
`n² + 3n + 4m + 2 ≤ U` and `8U < 2^w`, `matulaFull` halts with a value in real register `11`
within Matula's guarantee: `λ(G) ≤ a ≤ 3 λ(G)`. Cost at most `n (roundCost n m + 8) + 13`,
i.e. `O(n (n² + nm))`. -/
theorem matulaFull_triple {U : ℕ} (hn : 1 < n) (hU : n * n + 3 * n + 4 * m + 2 ≤ U)
    (hW : 8 * U < 2 ^ w) :
    Triple w p ω (fun st => st.regs 40 = n ∧ st.regs 41 = m ∧ st.regs 42 = 0 ∧ st.regs 43 = 0 ∧
        st.regs 44 = U ∧ HData G U st) matulaFull
      (fun o st => o = .normal ∧ G.minCut ≤ st.rregs 11 ∧ st.rregs 11 ≤ 3 * G.minCut)
      (fullCost n m) := by
  have hU1 : 1 ≤ U := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hW; omega
    · exact h
  have tW := triple_while (w := w) (p := p) (ω := ω) (I := MI G U) (e := guardF) (body := bodyF)
    (b := roundCost n m) (fun μ st _ => ⟨_, guard_eval st hw1⟩)
    (fun μ st hI hg => bodyF_T G hU hW μ st hI hg) n
  refine triple_cost_mono (triple_seq (B₂ := 4) (triple_conseq tW (fun st ⟨h40, h41, h42, h43, h44, hd⟩ =>
    ⟨h44, Or.inl ⟨h43, n, m, G, h40, by omega, le_rfl, h41, le_rfl, hd,
      by rw [h42]; exact rinv_init G hn _, rfl⟩⟩) (fun o st h => h) le_rfl) ?_) ?_
  swap
  · unfold fullCost; simp [guardF, Expr.size]
  refine lift fun st ⟨μ, ⟨h44, hc⟩, hg0⟩ => ?_
  rcases hc with ⟨h43, k, mc, H, h40, hk0, hkn, h41, hmc, hd, hinv, hμ⟩ | ⟨h43, -, hG⟩
  · have hk : k ≤ 1 := by
      by_contra hk
      rw [guard_eval st hw1, h40, h43] at hg0
      simp [show 1 < k by omega] at hg0
    have hG := rinv_final hinv hk
    have e : (Expr.reg 43).eval w st = some 0 := by simp [Expr.eval, h43]
    refine X_fin (X_condF e (X_rassign' (r := 11) (e := .reg 10) (v := st.rregs 10)
      (by simp [RExpr.eval]))) ⟨rfl, ?_⟩ (by simp [Expr.size, RExpr.size])
    simpa [Guar, withR] using hG
  · have e : (Expr.reg 43).eval w st = some 1 := by simp [Expr.eval, h43]
    exact X_fin (X_condT e one_ne_zero X_nop) ⟨rfl, hG⟩ (by simp [Expr.size])

/-- The cost is `O(n (n² + nm + m))`. -/
lemma fullCost_le (n m : ℕ) :
    fullCost n m ≤ 1500 * n * (n * n + n * m + n + m + 1) + 13 := by
  unfold fullCost roundCost aggCost costM
  have h : 68 * (n * n) + 64 * m + 60 + (n * (n * 44 + m * 94 + 52) + 450 * n + 1100 * m + 200) +
      110 + 8 ≤ 1500 * (n * n + n * m + n + m + 1) := by nlinarith
  calc n * (68 * (n * n) + 64 * m + 60 + (n * (n * 44 + m * 94 + 52) + 450 * n + 1100 * m + 200) +
        110 + 8) + 13 ≤ n * (1500 * (n * n + n * m + n + m + 1)) + 13 := by
          gcongr
    _ = 1500 * n * (n * n + n * m + n + m + 1) + 13 := by ring

end Main

end ExactMinCut.Model.Programs.MatulaFull

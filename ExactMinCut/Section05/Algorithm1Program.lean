import Mathlib
import ExactMinCut.Section05.CandidatePipeline
import ExactMinCut.Section05.FamilyChoice
import ExactMinCut.Section05.CappedSampling
import ExactMinCut.Model.Programs.KKTVerify

/-!
# Algorithm 1 on the machine: chaining the Section 5 programs

Paper reference: §5.5, Algorithm 1 (steps 2–5): sample the tree-path system with the ratio coins
under the work cap `200(m + n)`, form the candidate pairs, evaluate them, and return the minimum
with the retained one-respecting value `μ`.

**Program** (`Alg1.alg1`): `capPass` (the verified capped sampling pass); on abort, the retained
value; otherwise `selProg; ubLoop; selProg` (candidate selection with the machine's own
least-index table) and, if some pair was listed, register glue, the candidate pipeline, and the
minimum with `μ`. The result is left in real register `78`.

**Main results** (namespace `ExactMinCut.Section05.Alg1`):
* `alg1_correct`: for every bit stream the run halts within `alg1Cost n m` operations (a
  polynomial bound) with `outputVec G T hT (sharedVec …)` — Algorithm 1's output on the shared
  stream, the quantity of `theorem_5_1_shared` — in real register `78`.
* `alg1_theorem_5_1`: hence, if `λ > 0` and a minimum cut 2-respects `T`, the machine's result
  equals `λ` with probability `> 1/10`.

**The pipeline for the machine's listing** (namespace `Pipeline.U`). `pipeline_triple` was stated
for a listing of `family G T samp`, whose orientation depends on `Classical.choice`, while the
machine lists `famU … (uMin …)`. `pipelineU_triple` proves the same conclusion (the minimum over
`family`) for a listing of `famU U` for any valid choice `U`, and additionally that register `31`
ends holding the node count `N` (so the program can read the result at `3N`). Only the bookkeeping
lemmas that read the listing hypothesis are new (`q_mem`, `q_ne`, `kept_cover`, `nu_mem`); the other
proofs are the pipeline file's, re-checked against the new hypothesis `ListsU`.

**Frames.** Syntactic register frames checked by evaluation (`noW`, `noRA`, `rregFrame`); the
sampling pass is run at a smaller word size `w₀` and widened (`exec_widen`), so it cannot write at
or above `2^w₀`, where the other inputs live (`below_frame`).

**Inputs assumed in the start state** (`Pre`, `Layout`; not computed by this program): the coin
parameters of (2) and the one-respecting values `A` and capacities in real memory, the retained
value `μ` in real register `77`, the tree's parent array, depths and the edge ends in word memory,
and the layout inequalities (disjoint regions, word-size bounds). Computing `A`, `μ`, the depths
and the coin parameters on the machine is not part of this file. The cost bound is polynomial
(`O(n³m + n⁴ + …)`), not the paper's linear time.
-/

namespace ExactMinCut.Section05.Alg1

open ExactMinCut.Model

/-! ### Syntactic register frames (checked by evaluation) -/

/-- `s` assigns no word register `r` (no `assign r`, no `flip r`, no call). -/
def noW (r : ℕ) : Stmt → Bool
  | .assign r' _ => r' != r
  | .flip r' => r' != r
  | .call _ _ _ => false
  | .seq s t => noW r s && noW r t
  | .cond _ s t => noW r s && noW r t
  | .loop _ b => noW r b
  | _ => true

lemma not_writes_of_noW {r : ℕ} : ∀ s : Stmt, noW r s = true → ¬ s.Writes r := by
  intro s
  induction s with
  | assign r' e => intro h; simpa [noW, Stmt.Writes] using h
  | flip r' => intro h; simpa [noW, Stmt.Writes] using h
  | call r' f a => intro h; simp [noW] at h
  | seq s t ihs iht =>
    intro h; simp only [noW, Bool.and_eq_true] at h
    simp only [Stmt.Writes, not_or]; exact ⟨ihs h.1, iht h.2⟩
  | cond e s t ihs iht =>
    intro h; simp only [noW, Bool.and_eq_true] at h
    simp only [Stmt.Writes, not_or]; exact ⟨ihs h.1, iht h.2⟩
  | loop e b ih => intro h; exact ih h
  | nop => intro _; simp [Stmt.Writes]
  | rassign _ _ => intro _; simp [Stmt.Writes]
  | store _ _ => intro _; simp [Stmt.Writes]
  | rstore _ _ => intro _; simp [Stmt.Writes]
  | ret _ => intro _; simp [Stmt.Writes]

/-- `s` assigns no real register `r` (no `rassign r`, no call). -/
def noRA (r : ℕ) : Stmt → Bool
  | .rassign r' _ => r' != r
  | .call _ _ _ => false
  | .seq s t => noRA r s && noRA r t
  | .cond _ s t => noRA r s && noRA r t
  | .loop _ b => noRA r b
  | _ => true

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Real-register frame.** A statement that assigns no real register `r` leaves it unchanged. -/
theorem rregFrame (r : ℕ) : ∀ (n : ℕ) (s : Stmt) (st : State) (o : Outcome) (st' : State)
    (c : ℕ), exec w p ω n s st = some (o, st', c) → noRA r s = true →
      st'.rregs r = st.rregs r := by
  intro n
  induction n with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ n ih =>
    intro s st o st' c h hw
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | assign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
    | rassign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        have hr : r' ≠ r := by simpa [noRA] using hw
        simp [Function.update_of_ne (Ne.symm hr)]
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | flip r' =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | seq s t =>
      simp only [noRA, Bool.and_eq_true] at hw
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hw.1
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          rw [ih t st1 _ _ _ h2 hw.2, ih s st _ _ _ h1 hw.1]
    | cond e s t =>
      simp only [noRA, Bool.and_eq_true] at hw
      rw [exec_cond_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split at h
        · simp at h
        · rename_i o1 st1 c1 h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hw.2
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hw.1
    | loop e b =>
      have hwb : noRA r b = true := hw
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; rfl
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ h1 hwb
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              rw [ih (.loop e b) st1 _ _ _ h2 hw, ih b st _ _ _ h1 hwb]
    | call r' f args => simp [noRA] at hw
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl

end ExactMinCut.Section05.Alg1

namespace ExactMinCut.Section05.Pipeline.U

open Finset Classical ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Section05
open ExactMinCut.Section05.FamilyChoice (famU ValidChoice famU_unordered uOf_valid family_eq_famU)

noncomputable section

/-! ### (A) The pipeline for a listing of `famU U` -/

section Nodes

variable {n m k : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
  {samp : Finset (Fin m)} {q : Fin k → T.TEdge × T.TEdge} {Uc : Finset (Fin m) → Fin n}

/-- `q` lists `famU G T samp Uc` for a valid choice `Uc`. -/
def ListsU (G : Multigraph (Fin n) (Fin m)) (T : RootedTree (Fin n)) (samp : Finset (Fin m))
    (Uc : Finset (Fin m) → Fin n) (q : Fin k → T.TEdge × T.TEdge) : Prop :=
  ValidChoice G Uc ∧ ∀ x, x ∈ famU G T samp Uc ↔ ∃ j, q j = x

lemma famU_family (hv : ValidChoice G Uc) {x : T.TEdge × T.TEdge}
    (hx : x ∈ famU G T samp Uc) : x ∈ family G T samp ∨ x.swap ∈ family G T samp := by
  obtain ⟨g, h⟩ := x
  rw [family_eq_famU]
  exact (famU_unordered hv (uOf_valid G T) g h).1 (Or.inl hx)

lemma family_famU (hv : ValidChoice G Uc) {x : T.TEdge × T.TEdge}
    (hx : x ∈ family G T samp) : x ∈ famU G T samp Uc ∨ x.swap ∈ famU G T samp Uc := by
  obtain ⟨g, h⟩ := x
  rw [family_eq_famU] at hx
  exact (famU_unordered (uOf_valid G T) hv g h).1 (Or.inl hx)

variable (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
include hqi hqs

lemma q_memU (j : Fin k) : q j ∈ famU G T samp Uc := (hqs.2 _).2 ⟨j, rfl⟩

lemma q_ne (j : Fin k) : ((q j).1 : Fin n) ≠ (q j).2 := by
  intro h
  rcases famU_family hqs.1 (q_memU hqi hqs j) with hm | hm
  · exact family_ne G hm (Subtype.ext h)
  · exact family_ne G hm (Subtype.ext h.symm)

lemma kept_shore_inj {s s' : ℕ} (hs : s < nK q) (hs' : s' < nK q)
    (h : shoreOf (q (kept q k)[s]) = shoreOf (q (kept q k)[s'])) : s = s' := by
  set j := (kept q k)[s]
  set j' := (kept q k)[s']
  have hj : ¬Dup q j := ((mem_kept q).1 (List.getElem_mem _)).2
  have hj' : ¬Dup q j' := ((mem_kept q).1 (List.getElem_mem _)).2
  have hjj : j = j' → s = s' := fun e => (List.Nodup.getElem_inj_iff (kept_nodup q k)).1 e
  rcases sub2_inj T (q j).1.2 (q j).2.2 (q_ne hqi hqs j) (q_ne hqi hqs j') h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply hjj; apply hqi
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · have hsw : q j = (q j').swap := Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact absurd ⟨j, hlt, hsw⟩ hj'
    · exact hjj heq
    · refine absurd ⟨j', hgt, ?_⟩ hj
      rw [hsw]; simp

lemma kept_cover {x : T.TEdge × T.TEdge} (hx : x ∈ family G T samp) :
    ∃ s, ∃ hs : s < nK q, shoreOf (q (kept q k)[s]) = T.sub2 x.1 x.2 := by
  have hj : ∃ j, shoreOf (q j) = T.sub2 x.1 x.2 := by
    rcases family_famU hqs.1 hx with hm | hm
    · obtain ⟨j, hj⟩ := (hqs.2 _).1 hm
      exact ⟨j, by rw [hj]; rfl⟩
    · obtain ⟨j, hj⟩ := (hqs.2 _).1 hm
      refine ⟨j, ?_⟩
      rw [hj]
      simp only [shoreOf, Prod.fst_swap, Prod.snd_swap]
      exact sub2_comm T _ _
  obtain ⟨j, hjx⟩ := hj
  rw [← hjx]
  have hmem : ∀ j0 : Fin k, ¬Dup q j0 → ∃ s, ∃ hs : s < nK q, (kept q k)[s] = j0 := by
    intro j0 hd
    obtain ⟨s, hs, he⟩ := List.mem_iff_getElem.1 ((mem_kept q).2 ⟨j0.2, hd⟩)
    exact ⟨s, hs, he⟩
  by_cases hd : Dup q j
  · obtain ⟨j', hlt, hsw⟩ := hd
    have hd' : ¬Dup q j' := by
      rintro ⟨i, hi, hi'⟩
      rw [hsw] at hi'
      simp only [Prod.swap_swap] at hi'
      have := hqi hi'
      rw [this] at hi
      exact absurd (hi.trans hlt) (lt_irrefl _)
    obtain ⟨s, hs, he⟩ := hmem j' hd'
    refine ⟨s, hs, ?_⟩
    rw [he, hsw]
    simp only [shoreOf, Prod.fst_swap, Prod.snd_swap]
    exact sub2_comm T _ _
  · obtain ⟨s, hs, he⟩ := hmem j hd
    exact ⟨s, hs, by rw [he]⟩

lemma nu_mem (s : Fin (nK q + 1)) : nu q s ∈ fam (LS G T samp) := by
  unfold nu
  split_ifs with h
  · apply mem_insert_of_mem
    rw [candShores_root]
    rcases famU_family hqs.1 (q_memU hqi hqs ((kept q k)[(s : ℕ)])) with hm | hm
    · exact mem_image.2 ⟨_, hm, rfl⟩
    · refine mem_image.2 ⟨_, hm, ?_⟩
      simp only [shoreOf, Prod.fst_swap, Prod.snd_swap]
      exact sub2_comm T _ _
  · exact univ_mem_fam


lemma nu_ne_univ {s : ℕ} (hs : s < nK q) : shoreOf (q (kept q k)[s]) ≠ univ := by
  intro h
  have := root_not_mem_sub2 T (q (kept q k)[s]).1.2 (q (kept q k)[s]).2.2
  rw [shoreOf] at h
  rw [h] at this
  exact this (mem_univ _)

lemma nu_inj : Function.Injective (nu q) := by
  intro s s' h
  unfold nu at h
  split_ifs at h with h1 h2 h2
  · exact Fin.ext (kept_shore_inj hqi hqs h1 h2 h)
  · exact absurd h (nu_ne_univ hqi hqs h1)
  · exact absurd h.symm (nu_ne_univ hqi hqs h2)
  · exact Fin.ext (by have := s.2; have := s'.2; omega)

lemma nu_surj {A : Finset (Fin n)} (hA : A ∈ fam (LS G T samp)) : ∃ s, nu q s = A := by
  rcases mem_insert.1 hA with rfl | hA
  · refine ⟨⟨nK q, by omega⟩, ?_⟩
    unfold nu; simp
  · rw [candShores_root] at hA
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hA
    obtain ⟨s, hs, he⟩ := kept_cover hqi hqs hx
    exact ⟨⟨s, by omega⟩, by unfold nu; simp only [hs, ↓reduceDIte]; exact he⟩

/-- The shore numbering as a map into the hierarchy's members. -/
def nuSub (s : Fin (nK q + 1)) : {A // A ∈ fam (LS G T samp)} := ⟨nu q s, nu_mem hqi hqs s⟩

lemma nuSub_bij : Function.Bijective (nuSub hqi hqs) :=
  ⟨fun s s' h => nu_inj hqi hqs (congrArg Subtype.val h),
   fun ⟨A, hA⟩ => by obtain ⟨s, hs⟩ := nu_surj hqi hqs hA; exact ⟨s, Subtype.ext hs⟩⟩

/-- **The machine's numbering of the hierarchy nodes** against `famTree`'s numbering. -/
def eNum : Fin (nK q + 1) ≃ Fin (hN (LS G T samp)) :=
  (Equiv.ofBijective _ (nuSub_bij hqi hqs)).trans (hEnc (LS G T samp)).symm

lemma nodeSet_eNum (s : Fin (nK q + 1)) : nodeSet (LS G T samp) (eNum hqi hqs s) = nu q s := by
  simp [eNum, nodeSet, nuSub]

lemma hN_eq : hN (LS G T samp) = nK q + 1 := by
  have := Fintype.card_congr (eNum hqi hqs)
  simpa using this.symm

end Nodes

section Hier

variable {n m k : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
  {samp : Finset (Fin m)} {q : Fin k → T.TEdge × T.TEdge} {Uc : Finset (Fin m) → Fin n}
variable (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
variable (hL : Laminar (LS G T samp))

/-- **The hierarchy tree in the machine's numbering** (`famTree` relabelled by `eNum`). -/
def mTree : RootedTree (Fin (nK q + 1)) :=
  relabel (famTree (LS G T samp) hL (candShores_nonempty_mem G)) (eNum hqi hqs)


include hqi hqs

lemma bitS_eq (j : ℕ) (hj : j < nK q + 1) :
    bitS q j = Hierarchy.encS (LS G T samp) (eNum hqi hqs ⟨j, hj⟩) := by
  rw [Hierarchy.encS_fin, nodeSet_eNum]; simp [bitS, hj]

include hL in
lemma fam_bitS (hn : 0 < n) : Hierarchy.Fam (nK q + 1) n (bitS q) := by
  have hF := Hierarchy.fam_encS hL (candShores_nonempty_mem G) hn
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun a ha b hb => ?_, fun a ha b hb hab => ?_⟩
  · rw [bitS_eq hqi hqs j hj]; exact hF.sub _ (eNum hqi hqs ⟨j, hj⟩).2
  · rw [bitS_eq hqi hqs j hj]; exact hF.ne _ (eNum hqi hqs ⟨j, hj⟩).2
  · rw [bitS_eq hqi hqs a ha, bitS_eq hqi hqs b hb]
    exact hF.lam _ (eNum hqi hqs ⟨a, ha⟩).2 _ (eNum hqi hqs ⟨b, hb⟩).2
  · rw [bitS_eq hqi hqs a ha, bitS_eq hqi hqs b hb] at hab
    have h1 := hF.inj _ (eNum hqi hqs ⟨a, ha⟩).2 _ (eNum hqi hqs ⟨b, hb⟩).2 hab
    have h2 := (eNum hqi hqs).injective (Fin.ext h1)
    exact congrArg Fin.val h2

include hL in
/-- **The hierarchy program's output is `mTree`'s parent.** -/
lemma parent_of_spec {i q0 : ℕ} (hi : i < nK q + 1)
    (h : Hierarchy.Spec (nK q + 1) (bitS q) i q0) :
    q0 = ((mTree hqi hqs hL).parent ⟨i, hi⟩ : ℕ) := by
  obtain ⟨hq0, h⟩ := h
  set e := eNum hqi hqs
  have hS : ∀ j (hj : j < nK q + 1), bitS q j = Hierarchy.encS (LS G T samp) (e ⟨j, hj⟩) :=
    fun j hj => bitS_eq hqi hqs j hj
  have hspec : Hierarchy.Spec (hN (LS G T samp)) (Hierarchy.encS (LS G T samp)) (e ⟨i, hi⟩) (e ⟨q0, hq0⟩) := by
    refine ⟨(e ⟨q0, hq0⟩).2, ?_⟩
    rw [hS i hi, hS q0 hq0] at h
    rcases h with ⟨rfl, hno⟩ | ⟨hss, hmin⟩
    · refine Or.inl ⟨rfl, fun j hj hs => ?_⟩
      set j' := e.symm ⟨j, hj⟩
      have := hno j' j'.2
      rw [hS j' j'.2] at this
      apply this
      have : e ⟨(j' : ℕ), j'.2⟩ = ⟨j, hj⟩ := by simp [j']
      rw [this]; exact hs
    · refine Or.inr ⟨hss, fun j hj hs => ?_⟩
      set j' := e.symm ⟨j, hj⟩
      have hj'e : e ⟨(j' : ℕ), j'.2⟩ = ⟨j, hj⟩ := by simp [j']
      have := hmin j' j'.2
      rw [hS j' j'.2, hj'e] at this
      exact this hs
  have hp := Hierarchy.spec_parent hL (candShores_nonempty_mem G) (e ⟨i, hi⟩) hspec
  have hp' : e ⟨q0, hq0⟩ =
      (famTree (LS G T samp) hL (candShores_nonempty_mem G)).parent (e ⟨i, hi⟩) := Fin.ext hp
  show q0 = (e.symm ((famTree (LS G T samp) hL (candShores_nonempty_mem G)).parent
    (e ⟨i, hi⟩)) : ℕ)
  rw [← hp']; simp

/-! #### Homes -/


include hL in
lemma isHome_pick {x y : Fin n} {s : Fin (nK q + 1)} (h : IsHome (q := q) x y s) :
    nu q s = pick ((fam (LS G T samp)).filter fun B => x ∈ B ∧ y ∈ B) := by
  set F := (fam (LS G T samp)).filter fun B => x ∈ B ∧ y ∈ B
  have hne : F.Nonempty := ⟨univ, mem_filter.2 ⟨univ_mem_fam, mem_univ _, mem_univ _⟩⟩
  obtain ⟨hP, hPmin⟩ := pick_spec hne
  obtain ⟨hPf, hxP, hyP⟩ := mem_filter.1 hP
  obtain ⟨s', hs'⟩ := nu_surj hqi hqs hPf
  have h1 : (nu q s).card ≤ (pick F).card := by rw [← hs']; exact h.2.2 s' (hs' ▸ hxP) (hs' ▸ hyP)
  have h2 : (pick F).card ≤ (nu q s).card :=
    hPmin _ (mem_filter.2 ⟨nu_mem hqi hqs s, h.1, h.2.1⟩)
  rcases laminar_fam hL _ (nu_mem hqi hqs s) _ hPf with h3 | h3 | h3
  · exact eq_of_subset_of_card_le h3 h2
  · exact (eq_of_subset_of_card_le h3 h1).symm
  · exact absurd hxP (disjoint_left.1 h3 h.1)

include hL in
lemma vHome_of {x : Fin n} {s : Fin (nK q + 1)} (h : IsHome (q := q) x x s) :
    vHome (LS G T samp) x = nu q s := by
  rw [isHome_pick hqi hqs hL h, vHome, containing]
  congr 1; ext B; simp

include hL in
lemma eHome_of {a : Fin m} {s : Fin (nK q + 1)}
    (h : IsHome (q := q) (G.ends a).1 (G.ends a).2 s) :
    eHome (LS G T samp) G a = nu q s := by
  rw [isHome_pick hqi hqs hL h, eHome, pairCont]


include hL in
/-- **The accumulated edge changes are the home values.** -/
theorem homeVal_eq (hv : Fin n → Fin (nK q + 1)) (he : Fin m → Fin (nK q + 1))
    (hvH : ∀ x, IsHome (q := q) x x (hv x)) (heH : ∀ a, IsHome (q := q) (G.ends a).1 (G.ends a).2 (he a))
    (s : Fin (nK q + 1)) :
    homeVal (LS G T samp) G (eNum hqi hqs s) =
      ∑ a, delta G (fun a => hv (G.ends a).1) (fun a => hv (G.ends a).2) he a s := by
  have hvE : ∀ v, vHome (LS G T samp) v = nodeSet (LS G T samp) (eNum hqi hqs s) ↔ hv v = s := by
    intro v; rw [vHome_of hqi hqs hL (hvH v), nodeSet_eNum]
    exact (nu_inj hqi hqs).eq_iff
  have heE : ∀ a, eHome (LS G T samp) G a = nodeSet (LS G T samp) (eNum hqi hqs s) ↔ he a = s := by
    intro a; rw [eHome_of hqi hqs hL (heH a), nodeSet_eNum]
    exact (nu_inj hqi hqs).eq_iff
  unfold homeVal
  simp only [hvE, heE]
  rw [sum_filter, sum_filter]
  have inner : ∀ a : Fin m, ∑ v, (if hv v = s then G.cap a * ((if (G.ends a).1 = v then (1 : ℝ)
      else 0) + (if (G.ends a).2 = v then 1 else 0)) else 0) =
      (if hv (G.ends a).1 = s then G.cap a else 0) + (if hv (G.ends a).2 = s then G.cap a else 0) := by
    intro a
    have : ∀ v, (if hv v = s then G.cap a * ((if (G.ends a).1 = v then (1 : ℝ) else 0) +
        (if (G.ends a).2 = v then 1 else 0)) else 0) =
        (if (G.ends a).1 = v then (if hv v = s then G.cap a else 0) else 0) +
        (if (G.ends a).2 = v then (if hv v = s then G.cap a else 0) else 0) := by
      intro v; split_ifs <;> ring
    rw [sum_congr rfl (fun v _ => this v), sum_add_distrib, sum_ite_eq, sum_ite_eq]
    simp
  have h1 : ∑ v, (if hv v = s then wdeg G v else 0) =
      ∑ a, ((if hv (G.ends a).1 = s then G.cap a else 0) +
        (if hv (G.ends a).2 = s then G.cap a else 0)) := by
    unfold wdeg
    rw [← sum_congr rfl (fun a _ => inner a), sum_comm]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [h1, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold delta
  ring

/-! #### The final value -/

lemma subtree_mTree (x : Fin (nK q + 1)) :
    ∑ u ∈ univ.filter (fun u => (mTree hqi hqs hL).Anc u x),
        homeVal (LS G T samp) G (eNum hqi hqs u) = G.cutCap (nu q x) := by
  set e := eNum hqi hqs
  set F := famTree (LS G T samp) hL (candShores_nonempty_mem G)
  have : ∑ u ∈ univ.filter (fun u => (mTree hqi hqs hL).Anc u x),
      homeVal (LS G T samp) G (e u) =
      ∑ u ∈ univ.filter (fun u => F.Anc u (e x)), homeVal (LS G T samp) G u := by
    rw [sum_filter, sum_filter]
    simp only [mTree, relabel_anc]
    exact e.sum_comp (fun u => if F.Anc u (e x) then homeVal (LS G T samp) G u else 0)
  rw [this, subtree_homeVal hL (candShores_nonempty_mem G) G (e x), nodeSet_eNum]

theorem inf_mTree {W : Type*} [Fintype W] [DecidableEq W] (π : Fin n → W)
    (hsurj : Function.Surjective π) (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w)
    (h : (family G T samp).Nonempty) :
    (univ.filter fun x => x ≠ (mTree hqi hqs hL).root).inf
        (fun x => ((G.cutCap (nu q x) : ℝ) : WithTop ℝ)) =
      (((family G T samp).inf' h fun x => G.cutCap (T.sub2 x.1 x.2) : ℝ) : WithTop ℝ) := by
  set e := eNum hqi hqs
  set F := famTree (LS G T samp) hL (candShores_nonempty_mem G)
  have hLne : (LS G T samp).Nonempty := by
    unfold LS candShores; exact (h.image _).image _
  have hmap : (univ.filter fun x => x ≠ (mTree hqi hqs hL).root).map e.toEmbedding =
      univ.filter fun y => y ≠ F.root := by
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩ h'
      apply hx
      show x = e.symm F.root
      rw [← h']; simp
    · intro hy
      refine ⟨e.symm y, fun h' => hy ?_, by simp⟩
      have : e (e.symm y) = e (e.symm F.root) := by rw [h']; rfl
      simpa using this
  have h1 : (univ.filter fun x => x ≠ (mTree hqi hqs hL).root).inf
        (fun x => ((G.cutCap (nu q x) : ℝ) : WithTop ℝ)) =
      (univ.filter fun y => y ≠ F.root).inf
        (fun y => ((G.cutCap (nodeSet (LS G T samp) y) : ℝ) : WithTop ℝ)) := by
    rw [← hmap, inf_map]
    congr 1; ext x; simp [e, nodeSet_eNum]
  have hfam := family_min_eq G π hsurj hπ T.root h
  rw [h1]
  have key : (univ.filter fun y => y ≠ F.root).inf
      (fun y => ((G.cutCap (nodeSet (LS G T samp) y) : ℝ) : WithTop ℝ)) =
      (((LS G T samp).inf' hLne G.cutCap : ℝ) : WithTop ℝ) := by
    rw [coe_inf']
    exact (inf_image _ (nodeSet (LS G T samp)) (WithTop.some ∘ G.cutCap)).symm.trans
      (congrArg (fun s => s.inf (WithTop.some ∘ G.cutCap))
        (image_nonroot hL (candShores_nonempty_mem G) (univ_not_mem_candShores G T.root)))
  rw [key]
  congr 1
  exact (evalCut_min G hfam.1 hLne).symm.trans hfam.2.2.2

end Hier

section Phase3

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m k : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
  {q : Fin k → T.TEdge × T.TEdge} {PB QB F0 CB EB RB : ℕ} {samp : Finset (Fin m)}
  {Uc : Finset (Fin m) → Fin n}

lemma homeR_unique
    (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
    (hL : Laminar (LS G T samp)) {x y : Fin n} {b : ℕ} (h : HomeR q x y b) :
    b = hidx q x y := by
  have h1 := isHome_pick hqi hqs hL (isHome_of_homeR h)
  have h2 := isHome_pick hqi hqs hL (isHome_of_homeR (hidx_spec (q := q) x y))
  have := nu_inj hqi hqs (h1.trans h2.symm)
  exact congrArg Fin.val this

/-- One scan and an addition (`sub = false`) or two subtractions (`sub = true`) at the home. -/
theorem scanUpd_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
    (hL : Laminar (LS G T samp)) (a : Fin m) (A : Fin (nK q + 1) → ℝ) (x y : Fin n) (sub : Bool) :
    Triple w p ω (fun s => Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a A s ∧ s.regs 16 = x ∧ s.regs 17 = y)
      (.seq scan (if sub then .seq subHome subHome else addHome))
      (fun o s => o = .normal ∧ Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a (fun s' => if sub then
          A s' - (if hidx q x y = s' then G.cap a else 0) - (if hidx q x y = s' then G.cap a else 0)
          else A s' + (if hidx q x y = s' then G.cap a else 0)) s)
      ((k + 1) * 74 + 60) := by
  have hw := hl.hw; have hrb := hl.rb
  have hK : nK q ≤ k := kept_length_le q k
  apply X_of
  rintro s ⟨hS, h16, h17⟩
  have sc := scan_triple (p := p) (ω := ω) hl s hS.1 x y h16 h17
  have hpost : Triple w p ω (fun t => t.mem = s.mem ∧ t.rmem = s.rmem ∧
        (∀ i, i ≠ 11 → i ≠ 12 → i ≠ 18 → i ≠ 19 → t.regs i = s.regs i) ∧ HomeR q x y (t.regs 18))
      (if sub then .seq subHome subHome else addHome)
      (fun o t => o = .normal ∧ Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a (fun s' => if sub then
          A s' - (if hidx q x y = s' then G.cap a else 0) - (if hidx q x y = s' then G.cap a else 0)
          else A s' + (if hidx q x y = s' then G.cap a else 0)) t) 36 := by
    apply X_of
    rintro t ⟨tm, trm, tfr, tH⟩
    have hb := tH.1
    have hbe : t.regs 18 = hidx q x y := homeR_unique hqi hqs hL tH
    have tS : Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
        a A t := by
      obtain ⟨⟨sI, s31, sR, sC⟩, s10, s13, s14, sA⟩ := hS
      refine ⟨⟨?_, (tfr 31 (by omega) (by omega) (by omega) (by omega)).trans s31,
        fun i hi u => by rw [tm]; exact sR i hi u, fun i hi => by rw [tm]; exact sC i hi⟩,
        (tfr 10 (by omega) (by omega) (by omega) (by omega)).trans s10,
        (tfr 13 (by omega) (by omega) (by omega) (by omega)).trans s13,
        (tfr 14 (by omega) (by omega) (by omega) (by omega)).trans s14,
        fun s' => by rw [trm]; exact sA s'⟩
      obtain ⟨g20, g21, g22, g23, g24, g26, g27, g28, g29, gP, gQ, gE, gR⟩ := sI
      exact ⟨(tfr 20 (by omega) (by omega) (by omega) (by omega)).trans g20,
        (tfr 21 (by omega) (by omega) (by omega) (by omega)).trans g21,
        (tfr 22 (by omega) (by omega) (by omega) (by omega)).trans g22,
        (tfr 23 (by omega) (by omega) (by omega) (by omega)).trans g23,
        (tfr 24 (by omega) (by omega) (by omega) (by omega)).trans g24,
        (tfr 26 (by omega) (by omega) (by omega) (by omega)).trans g26,
        (tfr 27 (by omega) (by omega) (by omega) (by omega)).trans g27,
        (tfr 28 (by omega) (by omega) (by omega) (by omega)).trans g28,
        (tfr 29 (by omega) (by omega) (by omega) (by omega)).trans g29,
        fun u => by rw [tm]; exact gP u, fun j => by rw [tm]; exact gQ j,
        fun e => by rw [tm]; exact gE e, fun e => by rw [trm]; exact gR e⟩
    obtain ⟨eH, eL, eC⟩ := rstore_home_eval hl tS hb rfl
    set hb' : Fin (nK q + 1) := ⟨t.regs 18, hb⟩ with hhb
    have hbe' : hidx q x y = hb' := Fin.ext (by simp [hhb, hbe])
    -- one update at the home slot
    have upd : ∀ (B : Fin (nK q + 1) → ℝ) (u : State) (c : ℝ),
        Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
          a B u → u.regs 18 = t.regs 18 →
        Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) a
          (fun s' => B s' + if hidx q x y = s' then c else 0)
          { u with rmem := (Function.update u.rmem (nK q + 1 + (nK q + 1) + t.regs 18)
              (B hb' + c)), touched := u.touch (nK q + 1 + (nK q + 1) + t.regs 18) } := by
      intro B u c hu hu18
      refine ⟨Ctx3_rstore hu.1 hl (by omega) _ _, hu.2.1, hu.2.2.1, hu.2.2.2.1, fun s' => ?_⟩
      simp only [Function.update_apply]
      by_cases hs : (s' : ℕ) = t.regs 18
      · have : s' = hb' := Fin.ext (by simp [hhb, hs])
        subst this
        rw [iteT (by rfl), hbe', iteT rfl]
      · rw [iteF (by omega), hu.2.2.2.2 s', hbe', iteF (fun h => hs (by rw [← h])), add_zero]
    cases sub
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine X_fin (X_rstore eH (rev_add eL eC)) ⟨rfl, ?_⟩
        (by simp only [Expr.size, RExpr.size, aHome, aCap]; omega)
      have := upd A t (G.cap a) tS rfl
      convert this using 2
    · simp only [↓reduceIte]
      set z := nK q + 1 + (nK q + 1) + t.regs 18 with hz
      set u1 : State :=
        { t with rmem := Function.update t.rmem z (A hb' - G.cap a), touched := t.touch z } with hu1
      have S1 := upd A t (-G.cap a) tS rfl
      have S1' : Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
          (RB := RB) a (fun s' => A s' - if hidx q x y = s' then G.cap a else 0) u1 := by
        convert S1 using 2
        split_ifs <;> ring
      obtain ⟨eH1, eL1, eC1⟩ := rstore_home_eval hl S1' hb (by simp [hu1])
      have S2 := upd _ u1 (-G.cap a) S1' (by simp [hu1])
      refine X_fin (X_seq (X_rstore eH (rev_sub eL eC)) (X_rstore eH1 (rev_sub eL1 eC1)))
        ⟨rfl, ?_⟩ (by simp only [Expr.size, RExpr.size, aHome, aCap]; omega)
      convert S2 using 2
      split_ifs <;> ring
  refine triple_cost_mono (triple_seq sc hpost) (by omega)

theorem scanAt_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
    (hL : Laminar (LS G T samp)) (a : Fin m) (A : Fin (nK q + 1) → ℝ) {r1 r2 : ℕ}
    (x y : Fin n) (h1 : r1 = 13 ∧ x = (G.ends a).1 ∨ r1 = 14 ∧ x = (G.ends a).2)
    (h2 : r2 = 13 ∧ y = (G.ends a).1 ∨ r2 = 14 ∧ y = (G.ends a).2) (sub : Bool) :
    Triple w p ω (Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB) a A) (scanAt r1 r2 sub)
      (fun o s => o = .normal ∧ Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a (fun s' => if sub then
          A s' - (if hidx q x y = s' then G.cap a else 0) - (if hidx q x y = s' then G.cap a else 0)
          else A s' + (if hidx q x y = s' then G.cap a else 0)) s)
      ((k + 1) * 74 + 70) := by
  have hS := scanUpd_triple (p := p) (ω := ω) hl hqi hqs hL a A x y sub
  have hrv : ∀ s, Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
      (RB := RB) a A s → ∀ (r : ℕ) (z : Fin n),
      (r = 13 ∧ z = (G.ends a).1 ∨ r = 14 ∧ z = (G.ends a).2) → s.regs r = z := by
    intro s hs r z hz
    unfold Stg at hs
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs.2.2.1
    · exact hs.2.2.2.1
  have t1 := TA (w := w) (p := p) (ω := ω) (r := 16) (e := .reg r1)
    (P := Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
      a A)
    (Q := fun s => Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
      (RB := RB) a A s ∧ s.regs 16 = x)
    (fun s hs => ⟨x, by rw [ev_reg, hrv s hs r1 x h1], Stg_regs hs (Or.inl rfl) x, by simp⟩)
  have t2 := TA (w := w) (p := p) (ω := ω) (r := 17) (e := .reg r2)
    (P := fun s => Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
      (RB := RB) a A s ∧ s.regs 16 = x)
    (Q := fun s => Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
      (RB := RB) a A s ∧ s.regs 16 = x ∧ s.regs 17 = y)
    (fun s hs => ⟨y, by rw [ev_reg, hrv s hs.1 r2 y h2], Stg_regs hs.1 (Or.inr rfl) y,
      by simp [hs.2], by simp⟩)
  refine triple_cost_mono (triple_seq t1 (triple_seq t2 hS)) ?_
  simp only [Expr.size]; omega

theorem scanAdd_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
    (hL : Laminar (LS G T samp)) (a : Fin m) (A : Fin (nK q + 1) → ℝ) {r1 r2 : ℕ}
    (x y : Fin n) (h1 : r1 = 13 ∧ x = (G.ends a).1 ∨ r1 = 14 ∧ x = (G.ends a).2)
    (h2 : r2 = 13 ∧ y = (G.ends a).1 ∨ r2 = 14 ∧ y = (G.ends a).2) :
    Triple w p ω (Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB) a A) (scanAt r1 r2 false)
      (fun o s => o = .normal ∧ Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a (fun s' => A s' + (if hidx q x y = s' then G.cap a else 0)) s)
      ((k + 1) * 74 + 70) := by
  simpa using scanAt_triple (p := p) (ω := ω) hl hqi hqs hL a A x y h1 h2 false

theorem scanSub_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
    (hL : Laminar (LS G T samp)) (a : Fin m) (A : Fin (nK q + 1) → ℝ) {r1 r2 : ℕ}
    (x y : Fin n) (h1 : r1 = 13 ∧ x = (G.ends a).1 ∨ r1 = 14 ∧ x = (G.ends a).2)
    (h2 : r2 = 13 ∧ y = (G.ends a).1 ∨ r2 = 14 ∧ y = (G.ends a).2) :
    Triple w p ω (Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB) a A) (scanAt r1 r2 true)
      (fun o s => o = .normal ∧ Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a (fun s' => A s' - (if hidx q x y = s' then G.cap a else 0) -
          (if hidx q x y = s' then G.cap a else 0)) s)
      ((k + 1) * 74 + 70) := by
  simpa using scanAt_triple (p := p) (ω := ω) hl hqi hqs hL a A x y h1 h2 true

theorem edgeBody_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
    (hL : Laminar (LS G T samp)) (r : ℕ) :
    Triple w p ω (EI (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB) (r + 1)) edgeBody
      (fun o s => o = .normal ∧ EI (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) r s) ((k + 1) * 222 + 240) := by
  have hw := hl.hw; have heb := hl.eb; have hcb := hl.cb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  apply X_of
  rintro s ⟨hC, h10, hA⟩
  have ham : s.regs 10 < m := by omega
  set a : Fin m := ⟨s.regs 10, ham⟩ with ha
  obtain ⟨sI, s31, sR, sC⟩ := hC
  have s28 : s.regs 28 = EB := sI.2.2.2.2.2.2.2.1
  obtain ⟨mU, mV⟩ := sI.2.2.2.2.2.2.2.2.2.2.2.1 a
  have eU : (aEdgeU (.reg 10)).eval w s = some (EB + (a + a)) := by
    unfold aEdgeU
    rw [ev_add (ev_reg 28) (ev_add (ev_reg 10) (ev_reg 10) (by omega)) (by rw [s28]; omega), s28]
  set s1 : State := { s with regs := Function.update s.regs 13 (G.ends a).1 } with hs1
  have eV : (Expr.load (aEdgeV (.reg 10))).eval w s1 = some (((G.ends a).2 : Fin n) : ℕ) := by
    have e1 : (aEdgeU (.reg 10)).eval w s1 = some (EB + (a + a)) := by
      rw [← eU]; simp [hs1, aEdgeU, Expr.eval]
    unfold aEdgeV
    rw [ev_load (ev_add e1 (ev_const hw1) (by omega))]
    simp only [hs1]; rw [show EB + (a + a) + 1 = EB + 2 * a + 1 by ring, mV]
  set s2 : State := { s1 with regs := Function.update s1.regs 14 (G.ends a).2 } with hs2
  have hS2 : Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
      a (accV G q a) s2 := by
    refine ⟨⟨Inp_regs (Inp_regs sI (by omega) _) (by omega) _, by simp [hs2, hs1, s31], sR, sC⟩,
      by simp [hs2, hs1, ha], by simp [hs2, hs1], by simp [hs2], fun s' => ?_⟩
    rw [show s2.rmem = s.rmem from rfl, hA s']
  set u := (G.ends a).1 with hu
  set v := (G.ends a).2 with hv
  set A1 : Fin (nK q + 1) → ℝ := fun s' => accV G q a s' + (if hidx q u u = s' then G.cap a else 0)
    with hA1
  set A2 : Fin (nK q + 1) → ℝ := fun s' => A1 s' + (if hidx q v v = s' then G.cap a else 0)
    with hA2
  set A3 : Fin (nK q + 1) → ℝ := fun s' => A2 s' - (if hidx q u v = s' then G.cap a else 0) -
    (if hidx q u v = s' then G.cap a else 0) with hA3
  have b1 := scanAdd_triple (p := p) (ω := ω) hl hqi hqs hL a (accV G q a) (r1 := 13) (r2 := 13)
    u u (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  have b2 := scanAdd_triple (p := p) (ω := ω) hl hqi hqs hL a A1 (r1 := 14) (r2 := 14)
    v v (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  have b3 := scanSub_triple (p := p) (ω := ω) hl hqi hqs hL a A2 (r1 := 13) (r2 := 14)
    u v (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  have hlast := TA (w := w) (p := p) (ω := ω) (r := 10) (e := .bin .add (.reg 10) (.const 1))
    (P := Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) a
      A3)
    (Q := EI (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) r)
    (fun t ht => ⟨a + 1, ?_, ?_⟩)
  · refine triple_cost_mono (X_seq (X_assign ((ev_load eU).trans (by
        rw [show EB + (a + a) = EB + 2 * a by ring, mU])))
      (X_seq (X_assign eV) (triple_seq (triple_conseq b1 (fun t ht => ht ▸ hS2) (fun _ _ h => h)
        le_rfl) (triple_seq b2 (triple_seq b3 hlast))))) ?_
    simp only [Expr.size, aEdgeU, aEdgeV]; omega
  · obtain ⟨-, t10, -, -, -⟩ := ht
    rw [ev_add (ev_reg 10) (ev_const hw1) (by rw [t10]; simp [ha]; omega), t10]
  · obtain ⟨⟨tI, t31, tR, tC⟩, t10, -, -, tA⟩ := ht
    refine ⟨⟨Inp_regs tI (by omega) _, by simp [t31], tR, tC⟩, by simp [ha]; omega, fun s' => ?_⟩
    rw [show ({ t with regs := Function.update t.regs 10 (↑a + 1) } : State).rmem = t.rmem from rfl,
      tA s']
    simp only [Function.update_self]
    have hsucc := accV_succ (G := G) (q := q) (a : ℕ) a.2 s'
    simp only [Fin.eta] at hsucc
    rw [hsucc]
    simp only [hA3, hA2, hA1, delta, h1f, h2f, h3f, hu, hv]
    by_cases c1 : hidx q (G.ends a).1 (G.ends a).1 = s' <;>
      by_cases c2 : hidx q (G.ends a).2 (G.ends a).2 = s' <;>
        by_cases c3 : hidx q (G.ends a).1 (G.ends a).2 = s' <;> simp [c1, c2, c3] <;> ring

theorem phase3_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
    (hL : Laminar (LS G T samp)) :
    Triple w p ω (Ctx3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB)) phase3
      (fun o s => o = .normal ∧ Post3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0)
        (CB := CB) (EB := EB) (RB := RB) s)
      ((k + 1) * 16 + m * ((k + 1) * 222 + 245) + 20) := by
  have hw := hl.hw; have hrb := hl.rb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hK : nK q ≤ k := kept_length_le q k
  set N := nK q + 1 with hN
  -- the initialisation loop
  let II : ℕ → State → Prop := fun r s =>
    Ctx3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) s ∧
      s.regs 10 = N - r ∧ r ≤ N ∧ ∀ s' : Fin N, (s' : ℕ) < N - r → s.rmem (N + N + s') = 0
  have hib : ∀ r, Triple w p ω (II (r + 1)) initBody (fun o s => o = .normal ∧ II r s) 12 := by
    intro r
    apply X_of
    rintro s ⟨hC, s10, hr, sZ⟩
    have s31 : s.regs 31 = N := hC.2.1
    have eH : (aHome (.reg 10)).eval w s = some (N + N + (N - (r + 1))) := by
      unfold aHome
      rw [ev_add (ev_add (ev_reg 31) (ev_reg 31) (by rw [s31]; omega)) (ev_reg 10)
        (by rw [s31, s10]; omega), s31, s10]
    refine X_fin (X_seq (X_rstore eH (by simp [RExpr.eval] : RExpr.zero.eval w s = some 0))
      (X_assign (r := 10) (v := N - r) ?_)) ⟨rfl, ?_, by simp, by omega, fun s' hs' => ?_⟩
      (by simp [Expr.size, RExpr.size, aHome])
    · rw [ev_add (ev_reg 10) (ev_const hw1) (by simp [s10]; omega)]
      simp only [s10]; congr 1; omega
    · exact ⟨Inp_regs (Inp_rstore hC.1 (by omega) _ _) (by omega) _, by simp [s31, hN], hC.2.2.1,
        hC.2.2.2⟩
    · simp only [Function.update_apply]
      by_cases h : (s' : ℕ) = N - (r + 1)
      · rw [iteT (by omega)]
      · rw [iteF (by omega)]; exact sZ s' (by omega)
  have hinit := triple_loop (w := w) (p := p) (ω := ω) (I := II)
    (e := .bin .lt (.reg 10) (.reg 31)) (b := 12)
    (fun r s hs => ⟨1, by
        rw [ev_lt (ev_reg 10) (ev_reg 31) hw1, hs.2.1, hs.1.2.1, iteT (by have := hs.2.2.1; omega)],
      one_ne_zero⟩)
    (fun s hs => by rw [ev_lt (ev_reg 10) (ev_reg 31) hw1, hs.2.1, hs.1.2.1, iteF (by omega)])
    hib N
  have hedge := triple_loop (w := w) (p := p) (ω := ω)
    (I := EI (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB))
    (e := .bin .lt (.reg 10) (.reg 21)) (b := (k + 1) * 222 + 240)
    (fun r s hs => ⟨1, by
        rw [ev_lt (ev_reg 10) (ev_reg 21) hw1, hs.1.1.2.1, iteT (by have := hs.2.1; omega)],
      one_ne_zero⟩)
    (fun s hs => by rw [ev_lt (ev_reg 10) (ev_reg 21) hw1, hs.1.1.2.1]; simp; have := hs.2.1; omega)
    (edgeBody_triple hl hqi hqs hL) m
  apply X_of
  intro s hC
  refine triple_cost_mono (X_seq (X_assign (r := 10) (v := 0) (ev_const (by omega)))
    (triple_seq (triple_conseq hinit (fun t ht => ?_) (fun o t ht => ht) le_rfl)
      (triple_seq (TA (Q := EI (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
          (EB := EB) (RB := RB) m) (fun t ht => ⟨0, ev_const (by omega), ?_⟩))
        (triple_conseq hedge (fun _ h => h) (fun o t ht => ⟨ht.1, ht.2.1, ?_⟩) le_rfl)))) ?_
  · subst ht
    exact ⟨⟨Inp_regs hC.1 (by omega) _, by simp [hC.2.1], hC.2.2.1, hC.2.2.2⟩, by simp, le_rfl,
      fun s' hs' => by simp at hs'⟩
  · obtain ⟨tC, -, -, tZ⟩ := ht
    refine ⟨⟨Inp_regs tC.1 (by omega) _, by simp [tC.2.1], tC.2.2.1, tC.2.2.2⟩, by simp,
      fun s' => ?_⟩
    rw [show ({ t with regs := Function.update t.regs 10 0 } : State).rmem = t.rmem from rfl,
      tZ s' (by simp)]
    simp [accV]
  · obtain ⟨-, t10, tA⟩ := ht.2
    intro s'; rw [tA s', show t.regs 10 = m by omega]
  · simp only [Expr.size]; ring_nf; omega

end Phase3

section Final

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m k : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
  {q : Fin k → T.TEdge × T.TEdge} {PB QB F0 CB EB RB : ℕ} {samp : Finset (Fin m)}
  {Uc : Finset (Fin m) → Fin n}

/-- The accumulated changes after all edges are the home values. -/
lemma accV_all (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
    (hL : Laminar (LS G T samp)) (s : Fin (nK q + 1)) :
    accV G q m s = homeVal (LS G T samp) G (eNum hqi hqs s) := by
  rw [homeVal_eq hqi hqs hL (fun x => hidx q x x) (fun a => hidx q (G.ends a).1 (G.ends a).2)
    (fun x => isHome_of_homeR (hidx_spec x x)) (fun a => isHome_of_homeR (hidx_spec _ _)) s]
  unfold accV
  congr 1
  ext a; simp

/-- **The candidate evaluation for a listing of `famU U`** (any valid choice `U`); as
`Pipeline.pipeline_triple`.

Input (`Inp`): a rooted spanning tree `T` (parent array), the candidate family listed injectively
as `q : Fin k → T.TEdge × T.TEdge` (its pairs as vertex numbers), the multigraph's edge ends and
capacities, in the layout `Lay`. With the contraction `π` of the sample (as in `family_min_eq`),
the program halts with `rmem (3N) = min_{(e,f) ∈ family} c(δ(sub2 e f))`, `N` the number of
hierarchy nodes (distinct candidate shores plus the universal set). Cost `≤ pipeCost n m k`:
`O(k·n² + k² + m·k)` — polynomial, not linear. -/
theorem pipelineU_triple {W : Type*} [Fintype W] [DecidableEq W] (π : Fin n → W)
    (hsurj : Function.Surjective π) (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w)
    (h : (family G T samp).Nonempty)
    (hqi : Function.Injective q) (hqs : ListsU G T samp Uc q)
    (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) :
    Triple w p ω (Inp G q PB QB F0 CB EB RB) pipeline
      (fun o s => o = .normal ∧
        s.rmem (hN (LS G T samp) + hN (LS G T samp) + hN (LS G T samp)) =
          (family G T samp).inf' h (fun x => G.cutCap (T.sub2 x.1 x.2)) ∧
        s.regs 31 = hN (LS G T samp))
      (pipeCost n m k) := by
  have hw := hl.hw; have hcb := hl.cb; have hf4 := hl.f4; have hn := hl.hn
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hL : Laminar (LS G T samp) := family_laminar π hsurj hπ T.root
  have hK : nK q ≤ k := kept_length_le q k
  have hNn : (nK q + 1) * n ≤ (k + 1) * n := Nat.mul_le_mul_right n (by omega)
  have hNN : (nK q + 1) * (nK q + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hNe : hN (LS G T samp) = nK q + 1 := hN_eq hqi hqs
  set T' := mTree hqi hqs hL with hT'
  -- the evaluation, from the hierarchy layout and the home values
  have hE : ∀ (R : ℕ → ℝ), (∀ x : Fin (nK q + 1),
      R (nK q + 1 + (nK q + 1) + x) = homeVal (LS G T samp) G (eNum hqi hqs x)) →
      ∀ σ : Fin (nK q + 1) ≃ Fin (nK q + 1), TreeDP.Topo T' σ →
      Triple w p ω (fun t => TreeDP.Layout T' σ t ∧ t.rmem = R)
        (.seq (.assign 0 (.reg 1)) evalProg)
        (fun o t => o = .normal ∧
          t.rmem (hN (LS G T samp) + hN (LS G T samp) + hN (LS G T samp)) =
            (family G T samp).inf' h fun x => G.cutCap (T.sub2 x.1 x.2))
        (90 * (nK q + 1) + 13) := by
    intro R hR σ hσ
    have hev := evalProg_triple (w := w) (p := p) (ω := ω) (by omega) T' σ hσ
      (fun x => homeVal (LS G T samp) G (eNum hqi hqs x))
    have ha : Triple w p ω (fun t => TreeDP.Layout T' σ t ∧ t.rmem = R) (.assign 0 (.reg 1))
        (fun o t => o = .normal ∧ (TreeDP.Layout T' σ t ∧ t.regs 0 = nK q + 1 ∧
          ∀ x : Fin (nK q + 1), t.rmem (nK q + 1 + (nK q + 1) + x) =
            homeVal (LS G T samp) G (eNum hqi hqs x))) 2 := by
      refine TA (fun t ht => ⟨nK q + 1, by rw [ev_reg, ht.1.1], ?_, by simp, fun x => ?_⟩)
      · obtain ⟨⟨l1, l2, l3⟩, -⟩ := ht
        refine ⟨?_, fun j hj => l2 j hj, fun v => l3 v⟩
        show Function.update t.regs 0 (nK q + 1) 1 = nK q + 1
        rw [Function.update_of_ne (by omega)]; exact l1
      · show t.rmem _ = _
        rw [ht.2]; exact hR x
    refine triple_cost_mono (triple_seq ha (triple_conseq hev (fun _ h => h)
      (fun o t ht => ⟨ht.1, ?_⟩) le_rfl)) (by omega)
    have hacc := ht.2
    simp only [hT', subtree_mTree hqi hqs hL] at hacc
    rw [inf_mTree hqi hqs hL π hsurj hπ h] at hacc
    unfold accOf at hacc
    rw [hNe]
    split_ifs at hacc with h4
    · exact absurd hacc.symm WithTop.coe_ne_top
    · exact WithTop.coe_injective hacc
  -- after phase 3
  have htail : ∀ s, Post3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
      (RB := RB) s →
      Triple w p ω (· = s) (.seq setupH (.seq Hierarchy.hierProg (.seq (.assign 0 (.const 0))
        (.seq TopoOrder.topoProg (.seq (.assign 0 (.reg 1)) evalProg)))))
        (fun o s => o = .normal ∧
          s.rmem (hN (LS G T samp) + hN (LS G T samp) + hN (LS G T samp)) =
            (family G T samp).inf' h fun x => G.cutCap (T.sub2 x.1 x.2))
        (38 * (nK q + 1) * n + 64 * (nK q + 1) * (nK q + 1) + 98 * (nK q + 1) +
          151 * (nK q + 1) + 90 * (nK q + 1) + 80) := by
    intro s ⟨⟨sI, s31, sR, sC⟩, sA⟩
    have s20 : s.regs 20 = n := sI.1
    have s26 : s.regs 26 = F0 := sI.2.2.2.2.2.1
    set B := F0 - (nK q + 1 + (nK q + 1)) with hB
    set s3 : State := { { { s with regs := Function.update s.regs 1 (nK q + 1) } with
      regs := Function.update (Function.update s.regs 1 (nK q + 1)) 2 n } with
      regs := Function.update (Function.update (Function.update s.regs 1 (nK q + 1)) 2 n) 3 B }
      with hs3
    have e3 : (Expr.bin .sub (.reg 26) (.bin .add (.reg 31) (.reg 31))).eval w
        ({ s with regs := Function.update (Function.update s.regs 1 (nK q + 1)) 2 n } : State) =
          some B := by
      have r26 : (Function.update (Function.update s.regs 1 (nK q + 1)) 2 n) 26 = F0 := by
        simp [s26]
      have r31 : (Function.update (Function.update s.regs 1 (nK q + 1)) 2 n) 31 = nK q + 1 := by
        simp [s31]
      rw [ev_sub (ev_reg 26) (ev_add (ev_reg 31) (ev_reg 31) (by simp only; rw [r31]; omega))
        (by simp only; rw [r26]; omega)]
      simp only; rw [r26, r31]
    have hsetup : Triple w p ω (· = s) setupH (fun o x => o = .normal ∧ x = s3) 13 := by
      refine X_fin (X_seq (X_assign (r := 1) (v := nK q + 1) (by rw [ev_reg, s31]))
        (X_seq (X_assign (r := 2) (v := n) (by simp [ev_reg, s20])) (X_assign e3))) ⟨rfl, rfl⟩
        (by simp [Expr.size])
    have hFr : Hierarchy.Fr (nK q + 1) n B (bitS q) s3 := by
      refine ⟨by simp [hs3], by simp [hs3], by simp [hs3], fun j hj v hv => ?_⟩
      have hBN : B + (nK q + 1) + (nK q + 1) = F0 := by omega
      rw [hBN, show (s3.mem = s.mem) from rfl, sR j hj ⟨v, hv⟩]
      simp only [mem_bitS_iff hj hv]
    have hH := triple_rframe (Hierarchy.hierProg_triple (w := w) (p := p) (ω := ω)
      (fam_bitS hqi hqs hL hn) (B := B) (by omega) (by omega)) noRW_hierProg s.rmem
    have hT := triple_rframe (TopoOrder.topoProg_triple (w := w) (p := p) (ω := ω) (T := T')
      (by omega)) noRW_topoProg s.rmem
    have hR : ∀ x : Fin (nK q + 1), s.rmem (nK q + 1 + (nK q + 1) + x) =
        homeVal (LS G T samp) G (eNum hqi hqs x) := fun x => (sA x).trans (accV_all hqi hqs hL x)
    have hEx : Triple w p ω (fun t => ∃ σ, TreeDP.Layout T' σ t ∧ TreeDP.Topo T' σ ∧
          t.rmem = s.rmem) (.seq (.assign 0 (.reg 1)) evalProg)
        (fun o t => o = .normal ∧
          t.rmem (hN (LS G T samp) + hN (LS G T samp) + hN (LS G T samp)) =
            (family G T samp).inf' h fun x => G.cutCap (T.sub2 x.1 x.2))
        (90 * (nK q + 1) + 13) :=
      triple_exists_pre fun σ => fun t ⟨hl', ht', hr'⟩ => hE s.rmem hR σ ht' t ⟨hl', hr'⟩
    have hz : Triple w p ω (fun t => (Hierarchy.Fr (nK q + 1) n B (bitS q) t ∧
          ∀ i < nK q + 1, Hierarchy.Spec (nK q + 1) (bitS q) i (t.mem (nK q + 1 + i))) ∧
          t.rmem = s.rmem) (.assign 0 (.const 0))
        (fun o t => o = .normal ∧ ((t.regs 1 = nK q + 1 ∧
          (∀ u : Fin (nK q + 1), t.mem (nK q + 1 + u) = T'.parent u) ∧ t.regs 0 = 0) ∧
          t.rmem = s.rmem)) 2 := by
      refine TA (fun t ht => ⟨0, ev_const (by omega), ⟨?_, fun u => ?_, by simp⟩, ht.2⟩)
      · show Function.update t.regs 0 0 1 = nK q + 1
        rw [Function.update_of_ne (by omega)]; exact ht.1.1.1
      · exact parent_of_spec hqi hqs hL u.2 (ht.1.2 u u.2)
    have hHc : Triple w p ω (· = s3) Hierarchy.hierProg
        (fun o t => o = .normal ∧ ((Hierarchy.Fr (nK q + 1) n B (bitS q) t ∧
          ∀ i < nK q + 1, Hierarchy.Spec (nK q + 1) (bitS q) i (t.mem (nK q + 1 + i))) ∧
          t.rmem = s.rmem))
        (38 * (nK q + 1) * n + 64 * (nK q + 1) * (nK q + 1) + 98 * (nK q + 1) + 15) :=
      triple_conseq hH (fun t ht => by subst ht; exact ⟨hFr, rfl⟩)
        (fun o t ht => ⟨ht.1.1, ⟨ht.1.2.1, ht.1.2.2⟩, ht.2⟩) le_rfl
    have hTc : Triple w p ω (fun t => (t.regs 1 = nK q + 1 ∧
          (∀ u : Fin (nK q + 1), t.mem (nK q + 1 + u) = T'.parent u) ∧ t.regs 0 = 0) ∧
          t.rmem = s.rmem) TopoOrder.topoProg
        (fun o t => o = .normal ∧ ∃ σ, TreeDP.Layout T' σ t ∧ TreeDP.Topo T' σ ∧
          t.rmem = s.rmem) (151 * (nK q + 1) + 28) :=
      triple_conseq hT (fun t ht => ht) (fun o t ht => by
        obtain ⟨⟨ho, σ, hl', ht'⟩, hr⟩ := ht; exact ⟨ho, σ, hl', ht', hr⟩) le_rfl
    refine triple_cost_mono (X_seq hsetup (triple_seq hHc (triple_seq hz (triple_seq hTc hEx)))) ?_
    omega
  have htail' : ∀ s, Post3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
      (EB := EB) (RB := RB) s →
      Triple w p ω (· = s) (.seq setupH (.seq Hierarchy.hierProg (.seq (.assign 0 (.const 0))
        (.seq TopoOrder.topoProg (.seq (.assign 0 (.reg 1)) evalProg)))))
        (fun o t => o = .normal ∧
          t.rmem (hN (LS G T samp) + hN (LS G T samp) + hN (LS G T samp)) =
            (family G T samp).inf' h (fun x => G.cutCap (T.sub2 x.1 x.2)) ∧
          t.regs 31 = hN (LS G T samp))
        (38 * (nK q + 1) * n + 64 * (nK q + 1) * (nK q + 1) + 98 * (nK q + 1) +
          151 * (nK q + 1) + 90 * (nK q + 1) + 80) := by
    intro s hs st hst
    subst hst
    obtain ⟨N, o, st', c, he, ⟨ho, hv⟩, hc⟩ := htail st hs st rfl
    refine ⟨N, o, st', c, he, ⟨ho, hv, ?_⟩, hc⟩
    rw [regs_frame 31 N _ _ _ _ _ he (Alg1.not_writes_of_noW _ (by decide)), hs.1.2.1, hNe]
  have a1 : 38 * (nK q + 1) * n ≤ 38 * (k + 1) * n :=
    Nat.mul_le_mul_right n (Nat.mul_le_mul_left 38 (by omega))
  have a2 : 64 * (nK q + 1) * (nK q + 1) ≤ 64 * (k + 1) * (k + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 64 (by omega)) (by omega)
  refine triple_cost_mono (triple_seq (phase1_triple (p := p) (ω := ω) (G := G) (q := q) hl)
    (triple_seq (phase2_triple hl) (triple_seq (phase3_triple hl hqi hqs hL) (X_of htail')))) ?_
  unfold pipeCost
  omega

end Final

end

end ExactMinCut.Section05.Pipeline.U

namespace ExactMinCut.Section05.Alg1

open Finset Classical ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Section05 ExactMinCut.Section05.FamilyChoice
open scoped ENNReal

noncomputable section

/-! ### (B) Frames as triples -/

section TripleFrames

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem triple_rrframe {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω P s Q B) {r : ℕ} (hs : noRA r s = true) (v : ℝ) :
    Triple w p ω (fun st => P st ∧ st.rregs r = v) s (fun o st => Q o st ∧ st.rregs r = v) B := by
  rintro st ⟨hP, hv⟩
  obtain ⟨N, o, st', c, he, hQ, hc⟩ := h st hP
  exact ⟨N, o, st', c, he, ⟨hQ, (rregFrame r N s st o st' c he hs).trans hv⟩, hc⟩

end TripleFrames

/-! ### (C) The selection stage, keeping its input -/

section SelStage

open Pipeline Selection

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {samp : Finset (Fin m)}
variable {dv : Fin n → ℕ} {Ar : Fin n → ℝ} {L : Addr}
variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Selection with the machine's own table: `selProg; ubLoop; selProg`. -/
def selTwice : Stmt := .seq selProg (.seq ubLoop selProg)

lemma selTwice_noRW : noRW selTwice = true := by decide

lemma selTwice_noRA : noRA 77 selTwice = true := by decide

/-- The cost of `selTwice`. -/
def selTwiceCost (n m : ℕ) : ℕ := selCost n m + (n * m * 34 + 9 + selCost n m + 1) + 1

/-- `selTwice_famU`, also keeping the selection input (`Inp`, for some table). -/
theorem selTwice_rich (hl : Lay n m L w) (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩)
    (dP : L.PB + n ≤ L.UB ∨ L.UB + n ≤ L.PB) (dE : L.EB + 2 * m ≤ L.UB ∨ L.UB + n ≤ L.EB)
    (dS : L.SB + m ≤ L.UB ∨ L.UB + n ≤ L.SB) (dD : L.DB + n ≤ L.UB ∨ L.UB + n ≤ L.DB)
    (ub₀ : Fin n → Fin n) :
    Triple w p ω (Inp G T samp ub₀ dv Ar L) selTwice
      (fun o s => o = .normal ∧ (∃ ub, Inp G T samp ub dv Ar L s) ∧
        ∃ (k : ℕ) (q : Fin k → T.TEdge × T.TEdge),
        Function.Injective q ∧ (∀ x, x ∈ famU G T samp (uMin G T) ↔ ∃ j, q j = x) ∧
        s.regs 10 = k ∧
        ∀ j : Fin k, s.mem (L.OB + 2 * j) = (q j).1.1 ∧ s.mem (L.OB + 2 * j + 1) = (q j).2.1)
      (selTwiceCost n m) := by
  have hw := hl.hw; have pb := hl.pb; have eb := hl.eb; have sb := hl.sb; have db := hl.db
  have ubb := hl.ub; have s0 := hl.s0; have an := hl.an; have e0 := hl.e0
  refine triple_seq (X_of fun st hst => selProg_triple hl st hst) (X_of fun s hs => ?_)
  obtain ⟨-, -, hI, hT1, -⟩ := hs
  have hI' := hI
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩, hP, hE, hS, hD, hU, hAr⟩ :=
    hI'
  have hin : UbIn G (sbit G T samp) ub₀ L.S0 L.EB L.UB w s :=
    { r20 := h20, r21 := h21, r22 := h22, r24 := h24, r27 := h27, tab := hT1,
      ends := fun a => (hE a).1, ub0 := hU, dS := Or.inr ubb, dE := dE,
      hS := by omega, hE := by omega, hU := by omega, h1 := by omega }
  refine triple_seq (ubLoop_triple hin) (triple_conseq
    (X_of fun st hst => triple_conseq (selProg_triple hl st hst) (fun _ h => h)
      (fun o s' ⟨ho, h4⟩ => ⟨ho, ⟨_, h4.2.2.1⟩, listing_famU d0 hd (cur_sbit ub₀) hA h4⟩) le_rfl)
    (fun s' hs' => ?_) (fun _ _ h => h) le_rfl)
  obtain ⟨-, -, hr, hrm, hm, hu⟩ := hs'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun v => ?_, fun a => ⟨?_, ?_⟩,
    fun a => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
  all_goals first
    | rwa [hr _ (by norm_num)]
    | (rw [hm _ (by have := v.2; omega)]; first | exact hP v | exact hD v)
    | (rw [hm _ (by have := a.2; omega)]; first | exact (hE a).1 | exact (hE a).2 | exact hS a)
    | (rw [hrm]; exact hAr v)
    | exact hu v

end SelStage

/-! ### (D) The capped sampling stage, with frames -/

section CapStage

variable {w₀ w : ℕ} {p : Program}

lemma capPass_below : Below (· = 4) capPass := by
  simp [Below, SafeA, capPass, capEdge, capLoop, capBody, Section04.ratioBody]

lemma capPass_noRW : Pipeline.noRW capPass = true := by decide

lemma capPass_noRA : noRA 77 capPass = true := by decide

lemma capPass_noW {r : ℕ} (hr : 9 ≤ r) : noW r capPass = true := by
  simp [noW, capPass, capEdge, capLoop, capBody, Section04.ratioBody]
  omega

/-- **The capped pass, with frames.** Run at word size `w₀ ≤ w` (so that it cannot write at or
above `2^w₀`), it halts for every bit stream as in `capPass_start`, leaving memory at or above
`2^w₀`, real memory, registers `≥ 9` and real register `77` unchanged. -/
theorem capStage (hw₀ : 1 ≤ w₀) (hle : w₀ ≤ w) {m C : ℕ} {R : ℕ → ℝ} {a₀ : ℕ} {S : State}
    (hS : CapStart m C R a₀ S) (hm : 2 * m < 2 ^ w₀) (hC : C + 1 < 2 ^ w₀) (ω : ℕ → Bool) :
    ∃ N st' c, exec w p ω N capPass S = some (.normal, st', c) ∧ c ≤ 45 * C + 60 * m + 8 ∧
      (∀ x, 2 ^ w₀ ≤ x → st'.mem x = S.mem x) ∧ st'.rmem = S.rmem ∧
      (∀ r, 9 ≤ r → st'.regs r = S.regs r) ∧ st'.rregs 77 = S.rregs 77 ∧
      ((st'.regs 8 = 1 ∧ (C : ℝ≥0∞) < ∑ j ∈ Finset.range m, iters R a₀ ω j) ∨
       (st'.regs 8 = 0 ∧ ∑ j ∈ Finset.range m, iters R a₀ ω j ≤ C ∧
         ∀ j < m, st'.mem j = outBit R a₀ ω j)) := by
  obtain ⟨N, st', c, he, hc, hres⟩ := capPass_start (w := w₀) (p := p) hw₀ hS hm hC ω
  refine ⟨N, st', c, exec_widen hle N _ _ _ he, hc, ?_,
    Pipeline.rmem_frame N _ _ _ _ _ he capPass_noRW,
    fun r hr => regs_frame r N _ _ _ _ _ he (not_writes_of_noW _ (capPass_noW hr)),
    rregFrame 77 N _ _ _ _ _ he capPass_noRA, hres⟩
  exact (below_frame (· = 4) N _ _ _ _ _ he capPass_below
    (by rintro r rfl; rw [hS.r4]; positivity)).2

end CapStage

/-! ### (E) Mathematics of the readout -/

section Readout

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
variable {G : Multigraph V α} {T : RootedTree V}

lemma candVals_min_ne {μ : ℝ} {samp : Finset α} (h : (family G T samp).Nonempty) :
    (candVals G T μ samp).min' (insert_nonempty _ _) =
      min μ ((family G T samp).inf' h fun x => G.cutCap (T.sub2 x.1 x.2)) := by
  unfold candVals
  apply le_antisymm
  · apply le_min (min'_le _ _ (mem_insert_self _ _))
    obtain ⟨q₀, hq₀, hq₀v⟩ := exists_mem_eq_inf' h fun q => G.cutCap (T.sub2 q.1 q.2)
    rw [hq₀v, ← D_eq_cutCap]
    exact min'_le _ _ (mem_insert_of_mem (mem_image.2 ⟨q₀, hq₀, rfl⟩))
  · apply le_min' _ _ _
    intro y hy
    rcases mem_insert.1 hy with hy | hy
    · rw [hy]; exact min_le_left _ _
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
      exact (min_le_right _ _).trans
        ((inf'_le (fun q : T.TEdge × T.TEdge => G.cutCap (T.sub2 q.1 q.2)) hq).trans_eq
          (D_eq_cutCap G T q.1 q.2).symm)

lemma candVals_min_empty {μ : ℝ} {samp : Finset α} (h : family G T samp = ∅) :
    (candVals G T μ samp).min' (insert_nonempty _ _) = μ := by
  unfold candVals
  simp only [h, image_empty]
  simp

end Readout

/-! ### (F) The program -/

section Program

open Pipeline

/-- Copy the retained value (real register `77`) to the result register `78`. -/
def keepMu : Stmt := .rassign 78 (.reg 77)

/-- Address `3N` (register `31 = N`). -/
def three31 : Expr := .bin .add (.bin .add (.reg 31) (.reg 31)) (.reg 31)

/-- The result `min(μ, rmem(3N))` into real register `78`. -/
def finMin : Stmt :=
  .cond (.rle (.reg 77) (.load three31)) (.rassign 78 (.reg 77)) (.rassign 78 (.load three31))

/-- Registers for the pipeline (`k` from register `10`). -/
def glue (n m PB QB F0 CB EB RB : ℕ) : Stmt :=
  .seq (.assign 20 (.const n)) (.seq (.assign 21 (.const m)) (.seq (.assign 22 (.reg 10))
  (.seq (.assign 23 (.const PB)) (.seq (.assign 24 (.const QB)) (.seq (.assign 26 (.const F0))
  (.seq (.assign 27 (.const CB)) (.seq (.assign 28 (.const EB)) (.assign 29 (.const RB)))))))))

/-- **Algorithm 1 (steps 2–5) on the machine.** The capped sampling pass; on abort the retained
value; otherwise selection (with the machine's own table), and — if some candidate pair exists —
the candidate pipeline and the minimum with the retained value. The result is in real
register `78`. -/
def alg1 (n m PB QB F0 CB EB RB : ℕ) : Stmt :=
  .seq capPass (.cond (.reg 8) keepMu
    (.seq selTwice (.cond (.reg 10) (.seq (glue n m PB QB F0 CB EB RB) (.seq pipeline finMin))
      keepMu)))

lemma pipeline_noRA : noRA 77 pipeline = true := by decide

lemma glue_noRA (n m PB QB F0 CB EB RB : ℕ) : noRA 77 (glue n m PB QB F0 CB EB RB) = true := by
  simp [noRA, glue]

end Program


/-! ### (G) Stage triples -/

section Stages

open Pipeline

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem X_rassign {st : State} {r : ℕ} {e : RExpr} {v : ℝ} (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.rassign r e) (fun o x => o = .normal ∧ x.rregs r = v)
      (e.size + 1) :=
  triple_conseq (triple_rassign r e _) (fun x hx => by subst hx; exact ⟨v, h, rfl, by simp⟩)
    (fun _ _ h => h) le_rfl

theorem keepMu_triple (st : State) :
    Triple w p ω (· = st) keepMu (fun o x => o = .normal ∧ x.rregs 78 = st.rregs 77) 2 :=
  X_rassign (r := 78) (e := .reg 77) rfl

theorem glue_triple {n m PB QB F0 CB EB RB : ℕ} (st : State) (h1 : n < 2 ^ w) (h2 : m < 2 ^ w)
    (h3 : PB < 2 ^ w) (h4 : QB < 2 ^ w) (h5 : F0 < 2 ^ w) (h6 : CB < 2 ^ w) (h7 : EB < 2 ^ w)
    (h8 : RB < 2 ^ w) :
    Triple w p ω (· = st) (glue n m PB QB F0 CB EB RB)
      (fun o x => o = .normal ∧ x.mem = st.mem ∧ x.rmem = st.rmem ∧ x.rregs = st.rregs ∧
        x.regs 20 = n ∧ x.regs 21 = m ∧ x.regs 22 = st.regs 10 ∧ x.regs 23 = PB ∧
        x.regs 24 = QB ∧ x.regs 26 = F0 ∧ x.regs 27 = CB ∧ x.regs 28 = EB ∧ x.regs 29 = RB) 30 := by
  refine X_fin (X_seq (X_assign (r := 20) (ev_const h1)) (X_seq (X_assign (r := 21) (ev_const h2))
    (X_seq (X_assign (r := 22) (ev_reg 10)) (X_seq (X_assign (r := 23) (ev_const h3))
    (X_seq (X_assign (r := 24) (ev_const h4)) (X_seq (X_assign (r := 26) (ev_const h5))
    (X_seq (X_assign (r := 27) (ev_const h6)) (X_seq (X_assign (r := 28) (ev_const h7))
    (X_assign (r := 29) (ev_const h8)))))))))) ?_ (by simp [Expr.size])
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp

theorem finMin_triple {N : ℕ} {val μ : ℝ} (hN : N + N + N < 2 ^ w) (hw0 : 0 < w) :
    Triple w p ω (fun st => st.regs 31 = N ∧ st.rmem (N + N + N) = val ∧ st.rregs 77 = μ) finMin
      (fun o st => o = .normal ∧ st.rregs 78 = min μ val) 20 := by
  rintro st ⟨h31, hv, hμ⟩
  have e3 : three31.eval w st = some (st.regs 31 + st.regs 31 + st.regs 31) :=
    ev_add (ev_add (ev_reg 31) (ev_reg 31) (by omega)) (ev_reg 31) (by omega)
  rw [h31] at e3
  have eL : (RExpr.load three31).eval w st = some val := by
    simp [RExpr.eval, e3, hv]
  have eR : (RExpr.reg 77).eval w st = some μ := by simp [RExpr.eval, hμ]
  by_cases hle : μ ≤ val
  · have he : (Expr.rle (.reg 77) (.load three31)).eval w st = some 1 := by
      simp [Expr.eval, eL, eR, hle, hw0]
    have := X_condT (p := p) (ω := ω) (t := .rassign 78 (.load three31)) he one_ne_zero
      (X_rassign (r := 78) eR)
    obtain ⟨N', o, st', c, hex, ⟨ho, h78⟩, hc⟩ := this st rfl
    refine ⟨N', o, st', c, hex, ⟨ho, by rw [h78, min_eq_left hle]⟩, ?_⟩
    simp [Expr.size, RExpr.size, three31] at hc; omega
  · have he : (Expr.rle (.reg 77) (.load three31)).eval w st = some 0 := by
      simp [Expr.eval, eL, eR, hle, hw0]
    have := X_condF (p := p) (ω := ω) (s := .rassign 78 (.reg 77)) he
      (X_rassign (r := 78) eL)
    obtain ⟨N', o, st', c, hex, ⟨ho, h78⟩, hc⟩ := this st rfl
    refine ⟨N', o, st', c, hex, ⟨ho, by rw [h78, min_eq_right (le_of_not_ge hle)]⟩, ?_⟩
    simp [Expr.size, RExpr.size, three31] at hc; omega

lemma lay_mono {n m k K PB QB F0 CB EB RB : ℕ}
    (h : Pipeline.Lay PB QB F0 CB EB RB (n := n) (m := m) (k := K) w) (hk : k ≤ K) :
    Pipeline.Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w := by
  have qb := h.qb; have f4 := h.f4; have rb := h.rb; have hw := h.hw
  have cb : F0 + (k + 1) * n ≤ CB :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right n (by omega)) F0) h.cb
  exact ⟨h.pb, by omega, h.eb, by omega, cb, by omega, by omega, h.hn⟩

lemma card_listing_le {n k : ℕ} {T : RootedTree (Fin n)} {q : Fin k → T.TEdge × T.TEdge}
    (hqi : Function.Injective q) : k ≤ n * n := by
  have h1 := Fintype.card_le_of_injective q hqi
  have h2 : Fintype.card T.TEdge ≤ n := by
    have := Fintype.card_subtype_le (fun v : Fin n => v ≠ T.root)
    simp only [Fintype.card_fin] at this
    exact this
  simp only [Fintype.card_fin, Fintype.card_prod] at h1
  exact h1.trans (Nat.mul_le_mul h2 h2)

lemma pipeCost_mono {n m k K : ℕ} (hk : k ≤ K) : pipeCost n m k ≤ pipeCost n m K := by
  unfold pipeCost
  gcongr

end Stages

/-! ### (H) Algorithm 1 computes `output` -/

section Main

open Pipeline Selection

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
variable {w₀ w : ℕ} {p : Program}

/-- The memory layout of the whole run. The sampling pass writes its bits at `0, …, m − 1`
(the selection's sample region, `SB = 0`) and runs at word size `w₀`, below all other input
regions; the selection and the pipeline share the parent array, the edge ends and the listing. -/
structure Layout (n m : ℕ) (L : Addr) (F0 CB RB w₀ w : ℕ) : Prop where
  sel : Selection.Lay n m L w
  sb : L.SB = 0
  pipe : Pipeline.Lay L.PB L.OB F0 CB L.EB RB (n := n) (m := m) (k := n * n) w
  hPB : 2 ^ w₀ ≤ L.PB
  hEB : 2 ^ w₀ ≤ L.EB
  hDB : 2 ^ w₀ ≤ L.DB
  hUB : 2 ^ w₀ ≤ L.UB
  dP : L.PB + n ≤ L.UB ∨ L.UB + n ≤ L.PB
  dE : L.EB + 2 * m ≤ L.UB ∨ L.UB + n ≤ L.EB
  dD : L.DB + n ≤ L.UB ∨ L.UB + n ≤ L.DB
  w0 : 1 ≤ w₀
  le : w₀ ≤ w
  hm : 2 * m < 2 ^ w₀
  hC : 200 * (m + n) + 1 < 2 ^ w₀

/-- The start state: the capped pass's start (cap `200(m + n)`, real memory `R`, stream position
`a₀`), the selection's registers and word inputs (parent array, edge ends, depths, any table),
and the retained value `μ` in real register `77`. -/
structure Pre (G : Multigraph (Fin n) (Fin m)) (T : RootedTree (Fin n)) (μ : ℝ) (R : ℕ → ℝ)
    (a₀ : ℕ) (ub₀ : Fin n → Fin n) (dv : Fin n → ℕ) (L : Addr) (S : State) : Prop where
  cap : CapStart m (200 * (m + n)) R a₀ S
  regs : S.regs 20 = n ∧ S.regs 21 = m ∧ S.regs 22 = L.S0 ∧ S.regs 23 = L.PB ∧
    S.regs 24 = L.EB ∧ S.regs 25 = L.SB ∧ S.regs 26 = L.DB ∧ S.regs 27 = L.UB ∧
    S.regs 28 = L.AN0 ∧ S.regs 29 = L.AB ∧ S.regs 30 = L.OB ∧ S.regs 31 = L.E0
  par : ∀ v : Fin n, S.mem (L.PB + v) = T.parent v
  ends : ∀ a : Fin m, S.mem (L.EB + 2 * a) = (G.ends a).1 ∧ S.mem (L.EB + 2 * a + 1) = (G.ends a).2
  dep : ∀ v : Fin n, S.mem (L.DB + v) = dv v
  ub : ∀ v : Fin n, S.mem (L.UB + v) = ub₀ v
  mu : S.rregs 77 = μ

/-- The cost bound of the whole run. -/
def alg1Cost (n m : ℕ) : ℕ :=
  9000 * (m + n) + 60 * m + selTwiceCost n m + pipeCost n m (n * n) + 100

/-- **Algorithm 1 on the machine computes Algorithm 1's output.** Suppose the start state holds
the coin parameters of (2) (for the retained value `μ`), the one-respecting values `A` (at
`AB`), the capacities (at `RB`), the tree's parent array, the edge ends and the depths. Then for
every bit stream the program halts, within `alg1Cost n m` operations, with
`outputVec … (sharedVec …)` — Algorithm 1's output on the shared stream — in real register
`78`. -/
theorem alg1_correct (hT : (univ : Finset T.TEdge).Nonempty) {L : Addr} {F0 CB RB : ℕ}
    (lay : Layout n m L F0 CB RB w₀ w) {R : ℕ → ℝ} {a₀ : ℕ} {ub₀ : Fin n → Fin n}
    {dv : Fin n → ℕ} {Ar : Fin n → ℝ} {S : State}
    (pre : Pre G T (retained G T hT) R a₀ ub₀ dv L S)
    (hRA : ∀ v : Fin n, R (L.AB + v) = Ar v) (hRc : ∀ a : Fin m, R (RB + a) = G.cap a)
    (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) (ω : ℕ → Bool) :
    ∃ N st' c, exec w p ω N (alg1 n m L.PB L.OB F0 CB L.EB RB) S = some (.normal, st', c) ∧
      c ≤ alg1Cost n m ∧
      st'.rregs 78 = outputVec G T hT (sharedVec (R := R) (a₀ := a₀) (Equiv.refl (Fin m)) ω) := by
  have hw := lay.sel.hw; have pb := lay.sel.pb; have eb := lay.sel.eb; have sb := lay.sel.sb
  have db := lay.sel.db; have ubb := lay.sel.ub
  have hPB := lay.hPB; have hEB := lay.hEB; have hDB := lay.hDB; have hUB := lay.hUB
  have hm := lay.hm; have hC := lay.hC; have hle := lay.le
  have hww : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hle
  have ppb := lay.pipe.pb; have pqb := lay.pipe.qb; have peb := lay.pipe.eb
  have pf4 := lay.pipe.f4; have pcb := lay.pipe.cb; have prb := lay.pipe.rb
  have phw := lay.pipe.hw; have phn := lay.pipe.hn
  set μ := retained G T hT with hμ
  -- the capped pass
  obtain ⟨N1, st1, c1, he1, hc1, hmem1, hrm1, hreg1, hrr1, hres1⟩ :=
    capStage (p := p) lay.w0 lay.le pre.cap lay.hm lay.hC ω
  have htarget : capResult G T hT (Equiv.refl (Fin m)) st1 =
      outputVec G T hT (sharedVec (R := R) (a₀ := a₀) (Equiv.refl (Fin m)) ω) :=
    capResult_eq hT (Equiv.refl (Fin m)) ω (by simpa [Fintype.card_fin, add_comm] using hres1)
  have hmu1 : st1.rregs 77 = μ := hrr1.trans pre.mu
  have hR1 : st1.rmem = R := hrm1.trans pre.cap.rmem
  -- the rest of the program, from the state after the pass
  have hrest : Triple w p ω (· = st1)
      (.cond (.reg 8) keepMu (.seq selTwice (.cond (.reg 10)
        (.seq (glue n m L.PB L.OB F0 CB L.EB RB) (.seq pipeline finMin)) keepMu)))
      (fun o x => o = .normal ∧ x.rregs 78 = capResult G T hT (Equiv.refl (Fin m)) st1)
      (1 + (selTwiceCost n m + (1 + (30 + (pipeCost n m (n * n) + 20 + 1) + 1) + 1) + 1) + 1) := by
    rcases hres1 with ⟨h8, -⟩ | ⟨h8, -, hout⟩
    · -- abort: the retained value
      have hc : capResult G T hT (Equiv.refl (Fin m)) st1 = μ := by
        simp [capResult, h8, hμ]
      refine triple_cost_mono (triple_conseq (X_condT (ev_reg 8) (by rw [h8]; norm_num)
        (keepMu_triple st1)) (fun _ h => h) (fun o x ⟨ho, hx⟩ => ⟨ho, by rw [hx, hmu1, hc]⟩)
        le_rfl) (by simp only [Expr.size]; omega)
    · -- no abort: the sample written by the pass
      set samp1 : Finset (Fin m) := univ.filter fun a => st1.mem a = 1 with hsamp1
      have hc : capResult G T hT (Equiv.refl (Fin m)) st1 =
          (candVals G T μ samp1).min' (insert_nonempty _ _) := by
        have h8' : ¬ st1.regs 8 = 1 := by rw [h8]; norm_num
        unfold capResult; simp only [h8', ↓reduceIte]; rfl
      have hbit : ∀ a : Fin m, st1.mem a = Selection.ind (a ∈ samp1) := by
        intro a
        have hb : st1.mem a = 0 ∨ st1.mem a = 1 := by
          rw [hout a a.2]; unfold outBit Section04.bitNat; split_ifs <;> simp
        simp only [Selection.ind, hsamp1, mem_filter, mem_univ, true_and]
        rcases hb with hb | hb <;> simp [hb]
      obtain ⟨r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩ := pre.regs
      have hI1 : Selection.Inp G T samp1 ub₀ dv Ar L st1 := by
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun v => ?_, fun a => ⟨?_, ?_⟩,
          fun a => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
        all_goals first
          | rwa [hreg1 _ (by norm_num)]
          | (rw [hmem1 _ (by omega)]; exact pre.par v)
          | (rw [hmem1 _ (by omega)]; exact pre.dep v)
          | (rw [hmem1 _ (by omega)]; exact pre.ub v)
          | (rw [hmem1 _ (by omega)]; exact (pre.ends a).1)
          | (rw [hmem1 _ (by omega)]; exact (pre.ends a).2)
          | (rw [lay.sb, zero_add]; exact hbit a)
          | (rw [hR1]; exact hRA v)
      have dS : L.SB + m ≤ L.UB ∨ L.UB + n ≤ L.SB := Or.inl (by rw [lay.sb]; omega)
      have hsel := triple_rrframe (Pipeline.triple_rframe
        (selTwice_rich (p := p) (ω := ω) (G := G) (T := T) (samp := samp1) lay.sel d0 hd hA lay.dP lay.dE dS lay.dD ub₀)
        selTwice_noRW R) selTwice_noRA μ
      -- after the selection
      set M : State → Prop := fun x => ((∃ ub, Selection.Inp G T samp1 ub dv Ar L x) ∧
        ∃ (k : ℕ) (q : Fin k → T.TEdge × T.TEdge),
        Function.Injective q ∧ (∀ x, x ∈ famU G T samp1 (uMin G T) ↔ ∃ j, q j = x) ∧
        x.regs 10 = k ∧
        ∀ j : Fin k, x.mem (L.OB + 2 * j) = (q j).1.1 ∧ x.mem (L.OB + 2 * j + 1) = (q j).2.1) ∧
        x.rmem = R ∧ x.rregs 77 = μ with hM
      have h1 : Triple w p ω (· = st1) selTwice (fun o x => o = .normal ∧ M x) (selTwiceCost n m) :=
        triple_conseq hsel (fun x hx => by subst hx; exact ⟨⟨hI1, hR1⟩, hmu1⟩)
          (fun o x ⟨⟨⟨ho, hI, hk⟩, hrm⟩, hmu⟩ => ⟨ho, ⟨hI, hk⟩, hrm, hmu⟩) le_rfl
      -- the branch on the number of listed pairs
      have hpos : Triple w p ω (fun x => M x ∧ ∃ v, (Expr.reg 10).eval w x = some v ∧ v ≠ 0)
          (.seq (glue n m L.PB L.OB F0 CB L.EB RB) (.seq pipeline finMin))
          (fun o x => o = .normal ∧ x.rregs 78 = capResult G T hT (Equiv.refl (Fin m)) st1)
          (30 + (pipeCost n m (n * n) + 20 + 1) + 1) := by
        rintro st ⟨⟨⟨⟨ub, hI⟩, k, q, hqi, hqs, h10, hout2⟩, hrm, hmu⟩, v, hv, hv0⟩
        have hvk : v = k := by
          simp only [Expr.eval, Option.some.injEq] at hv; rw [← hv, h10]
        have hk0 : 0 < k := by omega
        have hkn : k ≤ n * n := card_listing_le hqi
        have hfne : (family G T samp1).Nonempty := by
          have hmem := (hqs (q ⟨0, hk0⟩)).2 ⟨⟨0, hk0⟩, rfl⟩
          rcases Pipeline.U.famU_family (uMin_valid G T) hmem with h | h
          · exact ⟨_, h⟩
          · exact ⟨_, h⟩
        have hlay := lay_mono lay.pipe hkn
        have hg := glue_triple (w := w) (p := p) (ω := ω) (n := n) (m := m) (PB := L.PB) (QB := L.OB)
          (F0 := F0) (CB := CB) (EB := L.EB) (RB := RB) st (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, hP, hE, -, -, -, -⟩ := hI
        have hpipe := triple_rrframe (Pipeline.U.pipelineU_triple (p := p) (ω := ω)
          (compMap G samp1) (compMap_surj G samp1) (compMap_fib G samp1) hfne hqi
          ⟨uMin_valid G T, hqs⟩ hlay) pipeline_noRA μ
        have hNb : hN (LS G T samp1) ≤ k + 1 := by
          rw [Pipeline.U.hN_eq hqi ⟨uMin_valid G T, hqs⟩]
          exact Nat.succ_le_succ (kept_length_le q k)
        have hfin := finMin_triple (w := w) (p := p) (ω := ω) (N := hN (LS G T samp1))
          (val := (family G T samp1).inf' hfne fun x => G.cutCap (T.sub2 x.1 x.2)) (μ := μ)
          (by omega) (by
            rcases Nat.eq_zero_or_pos w with h0 | h0
            · subst h0; simp at hw
            · exact h0)
        have hval : capResult G T hT (Equiv.refl (Fin m)) st1 =
            min μ ((family G T samp1).inf' hfne fun x => G.cutCap (T.sub2 x.1 x.2)) := by
          rw [hc, candVals_min_ne hfne]
        have hall := triple_seq (triple_conseq hg (fun _ h => h)
            (fun o x ⟨ho, hxm, hxr, hxrr, x20, x21, x22, x23, x24, x26, x27, x28, x29⟩ =>
              ⟨ho, show Pipeline.Inp G q L.PB L.OB F0 CB L.EB RB x ∧ x.rregs 77 = μ from
                ⟨⟨x20, x21, by rw [x22, h10], x23, x24, x26, x27, x28, x29,
                  fun v => by rw [hxm]; exact hP v,
                  fun j => by rw [hxm]; exact hout2 j,
                  fun a => by rw [hxm]; exact hE a,
                  fun a => by rw [hxr, hrm]; exact hRc a⟩, by rw [hxrr]; exact hmu⟩⟩) le_rfl)
          (triple_seq (triple_conseq hpipe (fun _ h => h)
            (fun o x ⟨⟨ho, hv1, h31⟩, hmu'⟩ => ⟨ho, h31, hv1, hmu'⟩) le_rfl) hfin)
        obtain ⟨N', o, st', c, hex, ⟨ho, h78⟩, hc'⟩ := hall st rfl
        refine ⟨N', o, st', c, hex, ⟨ho, by rw [h78, hval]⟩, ?_⟩
        have := pipeCost_mono (n := n) (m := m) hkn
        omega
      have hzero : Triple w p ω (fun x => M x ∧ (Expr.reg 10).eval w x = some 0) keepMu
          (fun o x => o = .normal ∧ x.rregs 78 = capResult G T hT (Equiv.refl (Fin m)) st1) 2 := by
        rintro st ⟨⟨⟨-, k, q, hqi, hqs, h10, -⟩, -, hmu⟩, h0⟩
        have hk : k = 0 := by
          simp only [Expr.eval, Option.some.injEq] at h0; rw [← h10, h0]
        subst hk
        have hfe : family G T samp1 = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => ?_
          rcases Pipeline.U.family_famU (uMin_valid G T) hx with h | h
          · obtain ⟨j, -⟩ := (hqs _).1 h; exact j.elim0
          · obtain ⟨j, -⟩ := (hqs _).1 h; exact j.elim0
        obtain ⟨N', o, st', c, hex, ⟨ho, h78⟩, hc'⟩ := keepMu_triple (p := p) (ω := ω) st st rfl
        exact ⟨N', o, st', c, hex, ⟨ho, by rw [h78, hmu, hc, candVals_min_empty hfe]⟩, hc'⟩
      have h2 := triple_cond hpos hzero (fun x _ => ⟨x.regs 10, rfl⟩)
      have h12 := triple_seq h1 h2
      refine triple_cost_mono (X_condF (by rw [ev_reg, h8]) h12) ?_
      simp only [Expr.size]
      omega
  have hcap : Triple w p ω (· = S) capPass (fun o x => o = .normal ∧ x = st1) c1 :=
    fun st hst => ⟨N1, .normal, st1, c1, by rw [hst]; exact he1, ⟨rfl, rfl⟩, le_rfl⟩
  obtain ⟨N, o, st', c, he, ⟨ho, h78⟩, hc⟩ := triple_seq hcap hrest S rfl
  subst ho
  refine ⟨N, st', c, he, ?_, h78.trans htarget⟩
  unfold alg1Cost
  omega

/-- **Theorem 5.1 for the machine program.** If `λ > 0` and some minimum cut crosses at most two
edges of `T`, then with probability `> 1/10` the run's result (real register `78`) is `λ`. -/
theorem alg1_theorem_5_1 (hT : (univ : Finset T.TEdge).Nonempty) (hpos : 0 < G.minCut)
    {C : Finset (Fin n)} (hC : G.IsMinCut C) (hB : (treeBoundary T C).card ≤ 2)
    {L : Addr} {F0 CB RB : ℕ} (lay : Layout n m L F0 CB RB w₀ w) {R : ℕ → ℝ} {a₀ : ℕ}
    {ub₀ : Fin n → Fin n} {dv : Fin n → ℕ} {Ar : Fin n → ℝ} {S : State}
    (pre : Pre G T (retained G T hT) R a₀ ub₀ dv L S)
    (hR : ∀ a : Fin m, xOf R a = (treePathSystem G T).coinNum (retained G T hT) a ∧
      DOf R a = 2 * retained G T hT)
    (hRA : ∀ v : Fin n, R (L.AB + v) = Ar v) (hRc : ∀ a : Fin m, R (RB + a) = G.cap a)
    (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) :
    ENNReal.ofReal (1 / 10) < coins {ω | ∃ N st' c,
      exec w p ω N (alg1 n m L.PB L.OB F0 CB L.EB RB) S = some (.normal, st', c) ∧
        st'.rregs 78 = G.minCut} := by
  refine lt_of_lt_of_le (theorem_5_1_shared (R := R) (a₀ := a₀) hT hpos hC hB
    (Equiv.refl (Fin m)) hR) (MeasureTheory.measure_mono fun ω hω => ?_)
  obtain ⟨N, st', c, he, -, h78⟩ := alg1_correct (p := p) hT lay pre hRA hRc d0 hd hA ω
  exact ⟨N, st', c, he, h78.trans hω⟩

end Main

end

end ExactMinCut.Section05.Alg1

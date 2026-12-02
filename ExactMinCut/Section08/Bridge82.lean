import Mathlib
import ExactMinCut.MainTheoremMST
import ExactMinCut.Section08.CellSplitting
import ExactMinCut.Section07.PathMinimum

/-!
# Bridge between the faithful all-cells law and the §8.2 generation

Paper reference: §8.2 (paper.txt "8.2 Generating rounded occurrences"), Lemma 7.2, Lemma 8.3,
§8.3 ("An ordinary occurrence joins only the first partition separating its endpoints").

**Part A (deleting rejected occurrences).** `Del l l'`: `l'` is obtained from `l` by deleting
ordinary occurrences whose endpoints are already joined by initial-tree events listed earlier in
`l'`. Such deletions change neither any Kruskal-pass forest (`forest_eq_of_del`) nor the conceptual
state (`run_eq_of_del`).

**Part B (stopping identity, per configuration).** For deadlines `A` with `DeadlineOK` (the
initial-tree edges introduced by time `A a` join the ends of `a`) and any `c'` agreeing with `c` on
the cells of `a` ending at times `≤ A a` and empty above (`CutAt`): the first meeting time is the
same (`meetTO_cut`), the selections `selListAllO` have the same pass forests at every index
(`forest_selListAllO_cut`) and the same kernel value (`kerL_selListAllO_cut`).

**Part C (the paper's cells, Lemma 8.3).** `paperPt A D i = A k/(2^r 2D)`, `r = i / D`,
`k = 2D − i mod D`, enumerates (strictly decreasing, `paperPt_strictAnti`) exactly the points of
`gridSet A D` that are `≤ A` (`exists_paperPt`, `paperPt_le`); consecutive endpoints differ by the
paper's cell length `A/(2^r 2D)` (`paperPt_sub`, `prevPt_paperPt`). With per-edge grids
`gridSet (A a) D`, the all-cells law read on the paper cells (`readP`) is the product of
independent Poisson counts with the §8.2 means `paperMean = c_a A_a 2^{−r−1}/D`
(`cellLaw_map_readP`); these are `c_a A_a · cellProb` (`paperMean_eq_cellProb`), sum to `c_a A_a`
(`hasSum_paperMean`), and the per-edge total is `Pois(c_a A_a)` (`paper_total_law`).

**Part D (the step law).** `algLawSO_eq_paper`: with the paper's grids, the step law equals the
law of the selection applied to the §8.2 counts placed on their cells (`embP`). `algLawSO_eq_cut`:
for any grid, the step law equals that of the counts cut at the deadlines (`cutF`).

**Part E (Lemma 7.2 and the deadline).** `pathMinSel` (the chosen path-minimum tree edge, ties by
identifiers; `pathMinSel_eq_some_iff`), the groups `group` (`group_disjoint`,
`mem_tree_of_mem_group`, `biUnion_group`: a partition of the non-loop edges), `tau_eq_of_mem_group`
(`τ_e = κ_{f(e)}`). `connT` is the connection time; `deadlineOK_connT`, `connT_eq_of_path`, and
`connT_timesU`: with tree times `1024K/κ_f`, the connection time is `1024K/κ_{f(e)} = L/τ_e`.

**Part F (steps and tower).** `paperA = connT (mstSel …) (timesU …)`; `algOuterPaper` (the step
with per-edge grids `gridSet (L/τ_e) (1024K)`), its guarantee `algOuterPaper_guarantee` and law
`algOuterPaper_apply`; `algOuterSel_mst_apply_cut` and `algStepMST_apply_cut` (the formal tower's
step reads only cells before `L/τ_e`); `algStepPaper`, `algStepPaper_guarantee`, `stepFamPaper`,
`lawAtPaper`.

**Grid mismatch.** The formal tower (`algStepMST`) uses one grid `gridSet 1 (1024K)` for every
edge: cell endpoints `k/(2^r 2D)`, `r ∈ ℤ`. The paper's endpoints for an edge of group `E_f` are
`L k/(κ_f 2D 2^r)`, `r ≥ 0`, i.e. `gridSet (L/τ_e) D` cut at `L/τ_e`; these coincide with the
formal grid only when `L/τ_e` is a power of two. For the formal grid the cells read before the
deadline are those of `gridSet 1 D` ending `≤ L/τ_e` (their total mean is `c_a` times the largest
such endpoint, not `c_a L/τ_e`). The paper's cells are realized exactly by `algOuterPaper`.
-/

namespace ExactMinCut.Bridge82

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Probability ExactMinCut.Section10
  ExactMinCut.Section10.AlgStep ExactMinCut.StopMain ExactMinCut.StopExact
  ExactMinCut.Section10.LevelStopE4 ExactMinCut.OrderMain ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.TieMain ExactMinCut.Section09.CompSched ExactMinCut.MSTMain
open scoped ENNReal NNReal

noncomputable section

/-! ### Part A: deleting already-joined occurrences -/

section Del

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E)

/-- The initial-tree edges listed in an event list. -/
def treesIn (l : List (Event E)) : Finset E := univ.filter fun e => Event.tree e ∈ l

lemma mem_treesIn {l : List (Event E)} {e : E} : e ∈ treesIn l ↔ Event.tree e ∈ l := by
  simp [treesIn]

lemma treesIn_mono (l m : List (Event E)) : treesIn l ⊆ treesIn (l ++ m) := fun e he => by
  rw [mem_treesIn] at he ⊢; exact List.mem_append_left _ he

/-- `Del l l'`: `l'` arises from `l` by deleting ordinary occurrences whose endpoints are joined by
the initial-tree events already listed in (the kept prefix) `l'`. -/
inductive Del : List (Event E) → List (Event E) → Prop
  | nil : Del [] []
  | keep {l l' : List (Event E)} (ev : Event E) : Del l l' → Del (l ++ [ev]) (l' ++ [ev])
  | drop {l l' : List (Event E)} (a : E) : Del l l' →
      G.Joined (treesIn l') (G.ends a).1 (G.ends a).2 → Del (l ++ [Event.occ a]) l'

variable {G}

lemma kstep_fst_mono (s : Finset E × List (Event E)) (ev : Event E) : s.1 ⊆ (kstep G s ev).1 := by
  cases ev with
  | tree e => simp only [kstep]; split_ifs <;> simp [subset_insert]
  | occ e => simp only [kstep]; split_ifs <;> simp [subset_insert]

lemma kstep_fst_congr {s s' : Finset E × List (Event E)} (h : s.1 = s'.1) (ev : Event E) :
    (kstep G s ev).1 = (kstep G s' ev).1 := by
  cases ev with
  | tree e => simp only [kstep, h]
  | occ e => simp only [kstep, h]; split_ifs <;> simp

lemma forest_mono_snoc (l : List (Event E)) (ev : Event E) (i : ℕ) :
    forest G i l ⊆ forest G i (l ++ [ev]) := by
  rw [forest_snoc]
  split_ifs
  · exact kstep_fst_mono _ ev
  · exact le_rfl

/-- Every listed initial-tree edge has its endpoints joined by every pass forest. -/
lemma forest_tree_joined (l : List (Event E)) (i : ℕ) {e : E} (he : Event.tree e ∈ l) :
    G.Joined (forest G i l) (G.ends e).1 (G.ends e).2 := by
  induction l using List.reverseRecOn with
  | nil => simp at he
  | append_singleton l ev ih =>
    rcases List.mem_append.1 he with h | h
    · exact joined_mono G (forest_mono_snoc l ev i) (ih h)
    · rw [List.mem_singleton] at h
      subst h
      rw [forest_snoc, ite_eq_left (show Surv G i l (Event.tree e) from trivial)]
      simp only [kstep]
      split_ifs with hj
      · exact hj
      · exact joined_of_mem G (mem_insert_self _ _)

lemma joined_forest_of_treesIn (l : List (Event E)) (i : ℕ) {u v : V}
    (h : G.Joined (treesIn l) u v) : G.Joined (forest G i l) u v :=
  joined_lift G (fun _ hf => forest_tree_joined l i (mem_treesIn.1 hf)) h

/-- **Deleting already-joined occurrences does not change any pass forest.** -/
theorem forest_eq_of_del {l l' : List (Event E)} (h : Del G l l') :
    ∀ i, forest G i l = forest G i l' := by
  induction h with
  | nil => intro i; rfl
  | @keep l l' ev _ ih =>
    intro i
    rw [forest_snoc, forest_snoc]
    have hS : Surv G i l ev ↔ Surv G i l' ev := by
      cases ev with
      | tree e => exact Iff.rfl
      | occ e => simp only [Surv, ih]
    by_cases hs : Surv G i l ev
    · rw [ite_eq_left hs, ite_eq_left (hS.1 hs)]
      exact kstep_fst_congr (ih i) ev
    · rw [ite_eq_right hs, ite_eq_right (fun h' => hs (hS.2 h')), ih i]
  | @drop l l' a _ hj ih =>
    intro i
    rw [forest_snoc]
    split_ifs
    · simp only [kstep]
      have : G.Joined (pass G (inp G i l)).1 (G.ends a).1 (G.ends a).2 := by
        show G.Joined (forest G i l) _ _
        rw [ih i]; exact joined_forest_of_treesIn _ i hj
      rw [ite_eq_left this]
      exact ih i
    · exact ih i

lemma tree_mem_run (K : ℕ) (l : List (Event E)) {e : E} (he : Event.tree e ∈ l) :
    e ∈ (runEvents G K PState.empty l).tree := by
  have key : ∀ (st : PState E) (l : List (Event E)), st.tree ⊆ (runEvents G K st l).tree ∧
      (∀ e, Event.tree e ∈ l → e ∈ (runEvents G K st l).tree) := by
    intro st l
    induction l generalizing st with
    | nil => exact ⟨le_rfl, fun e he => by simp at he⟩
    | cons ev l ih =>
      have hstep : st.tree ⊆ (step G K st ev).tree := by
        cases ev with
        | tree e => simp [step, subset_insert]
        | occ e => simp only [step]; split_ifs <;> simp
      refine ⟨hstep.trans (ih _).1, fun e he => ?_⟩
      rcases List.mem_cons.1 he with h | h
      · subst h
        exact (ih _).1 (by simp [step])
      · exact (ih _).2 e h
  exact (key _ l).2 e he

/-- **Deleting already-joined occurrences does not change the conceptual state.** -/
theorem run_eq_of_del (K : ℕ) {l l' : List (Event E)} (h : Del G l l') :
    runEvents G K PState.empty l = runEvents G K PState.empty l' := by
  induction h with
  | nil => rfl
  | keep ev _ ih => simp only [runEvents, List.foldl_append] at ih ⊢; rw [ih]
  | drop a _ hj ih =>
    simp only [runEvents, List.foldl_append] at ih ⊢
    rw [ih]
    simp only [List.foldl_cons, List.foldl_nil, step]
    rw [dite_eq_right]
    rintro ⟨i, -, hi⟩
    apply hi
    refine joined_mono G (subset_union_left) (joined_lift G (fun f hf => ?_) hj)
    exact joined_of_mem G (tree_mem_run K _ (mem_treesIn.1 hf))

lemma Del.append_keep {l l' : List (Event E)} (h : Del G l l') (m : List (Event E)) :
    Del G (l ++ m) (l' ++ m) := by
  induction m using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton m ev ih => rw [← List.append_assoc, ← List.append_assoc]; exact ih.keep ev

lemma Del.append_drop {l l' : List (Event E)} (h : Del G l l') (a : E) (n : ℕ)
    (hj : G.Joined (treesIn l') (G.ends a).1 (G.ends a).2) :
    Del G (l ++ List.replicate n (Event.occ a)) l' := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    exact ih.drop a hj

end Del

/-! ### Part B: the stopping identity -/

section Stop

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {ord : ℕ → E} {lst : Finset E → List E}
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ}

/-- `c'` is `c` cut at the deadlines `A`: the same counts on the cells of `a` ending at times
`≤ A a`, none above. -/
def CutAt (Γ : E → Set ℝ) (A : E → ℝ) (c c' : E × ℝ → ℕ) : Prop :=
  ∀ a p, cv Γ c' a p = if p ≤ A a then cv Γ c a p else 0

/-- The deadline hypothesis: the initial-tree edges introduced by time `A a` join the endpoints
of `a`. -/
def DeadlineOK (G : Multigraph V E) (Tr : Finset E) (τ : E → ℝ) (A : E → ℝ) : Prop :=
  ∀ a, G.Joined (Tr.filter fun f => τ f ≤ A a) (G.ends a).1 (G.ends a).2

lemma cv_eq_of_mem {c : E × ℝ → ℕ} {a : E} {p : ℝ} (hp : p ∈ Γ a) : cv Γ c a p = c (a, p) := by
  simp [cv, hp]

lemma cv_ne_zero_mem {c : E × ℝ → ℕ} {a : E} {p : ℝ} (h : cv Γ c a p ≠ 0) : p ∈ Γ a := by
  by_contra hp; exact h (by simp [cv, hp])

variable {A : E → ℝ} {c c' : E × ℝ → ℕ}

lemma occSet_cut_sub (hcut : CutAt Γ A c c') (x : ℝ) : occSet Γ c' x ⊆ occSet Γ c x := by
  rintro p ⟨hpx, a, hpa, hne⟩
  refine ⟨hpx, a, hpa, ?_⟩
  have h := hcut a p
  rw [cv_eq_of_mem hpa, cv_eq_of_mem hpa] at h
  rw [h] at hne
  split_ifs at hne
  · exact hne
  · exact absurd rfl hne

lemma times_cut_sub (hcut : CutAt Γ A c c') {x : ℝ} (hfin : (occSet Γ c x).Finite) :
    times Γ Tr τ c' x ⊆ times Γ Tr τ c x := by
  intro p hp
  have hfin' := hfin.subset (occSet_cut_sub hcut x)
  rw [mem_times hfin'] at hp
  rw [mem_times hfin]
  rcases hp with h | h
  · exact Or.inl h
  · exact Or.inr (occSet_cut_sub hcut x h)

lemma lst_empty (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) : lst ∅ = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using (hlst ∅ a).1 ha

/-- The occurrence block of `evAtO`, cut or uncut. -/
lemma del_occ_block (hcut : CutAt Γ A c c') (p : ℝ) (R : List ℕ) :
    ∀ (l l' : List (Event E)), Del G l l' →
      (∀ r ∈ R, A (ord r) < p → G.Joined (treesIn l') (G.ends (ord r)).1 (G.ends (ord r)).2) →
      Del G (l ++ R.flatMap fun r => List.replicate (cv Γ c (ord r) p) (Event.occ (ord r)))
        (l' ++ R.flatMap fun r => List.replicate (cv Γ c' (ord r) p) (Event.occ (ord r))) := by
  induction R with
  | nil => intro l l' h _; simpa using h
  | cons r R ih =>
    intro l l' h hj
    simp only [List.flatMap_cons, ← List.append_assoc]
    rw [hcut (ord r) p]
    by_cases hp : p ≤ A (ord r)
    · rw [ite_eq_left hp]
      refine ih _ _ (h.append_keep _) fun r' hr' hlt => ?_
      exact joined_mono G (treesIn_mono _ _) (hj r' (List.mem_cons_of_mem _ hr') hlt)
    · rw [ite_eq_right hp, List.replicate_zero, List.append_nil]
      refine ih _ _ (h.append_drop _ _ (hj r List.mem_cons_self (not_le.1 hp)))
        fun r' hr' hlt => hj r' (List.mem_cons_of_mem _ hr') hlt

/-- The main list induction: walking the sorted event times. -/
lemma del_walk (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hA : DeadlineOK G Tr τ A)
    (hcut : CutAt Γ A c c') (x : ℝ) :
    ∀ (S : List ℝ) (pre pre' : List (Event E)), S.Pairwise (· < ·) → (∀ p ∈ S, p ≤ x) →
      Del G pre pre' → (∀ f ∈ Tr, τ f ≤ x → Event.tree f ∈ pre' ∨ τ f ∈ S) →
      Del G (pre ++ S.flatMap (evAtO ord lst Γ Tr τ c))
        (pre' ++ S.flatMap (evAtO ord lst Γ Tr τ c')) := by
  intro S
  induction S with
  | nil => intro pre pre' _ _ h _; simpa using h
  | cons p S ih =>
    intro pre pre' hS hSx h hinv
    rw [List.pairwise_cons] at hS
    simp only [List.flatMap_cons, ← List.append_assoc]
    -- the block at time `p`
    have hblock : Del G (pre ++ evAtO ord lst Γ Tr τ c p) (pre' ++ evAtO ord lst Γ Tr τ c' p) := by
      unfold evAtO
      rw [← List.append_assoc, ← List.append_assoc]
      refine del_occ_block hcut p _ _ _ (h.append_keep _) fun r _ hlt => ?_
      refine joined_mono G (fun f hf => ?_) (hA (ord r))
      rw [mem_filter] at hf
      have hfp : τ f < p := lt_of_le_of_lt hf.2 hlt
      have hpx : p ≤ x := hSx p List.mem_cons_self
      rcases hinv f hf.1 (by linarith) with h1 | h1
      · exact treesIn_mono _ _ (mem_treesIn.2 h1)
      · rcases List.mem_cons.1 h1 with h2 | h2
        · linarith
        · linarith [hS.1 _ h2]
    refine ih _ _ hS.2 (fun q hq => hSx q (List.mem_cons_of_mem _ hq)) hblock ?_
    intro f hf hfx
    rcases hinv f hf hfx with h1 | h1
    · exact Or.inl (List.mem_append_left _ h1)
    · rcases List.mem_cons.1 h1 with h2 | h2
      · left
        refine List.mem_append_right _ ?_
        unfold evAtO
        refine List.mem_append_left _ (List.mem_map.2 ⟨f, ?_, rfl⟩)
        rw [hlst]; exact mem_filter.2 ⟨hf, h2⟩
      · exact Or.inr h2

/-- **The cut event list is a deletion of the full one.** -/
theorem del_evAlgO (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hA : DeadlineOK G Tr τ A)
    (hcut : CutAt Γ A c c') {x : ℝ} (hfin : (occSet Γ c x).Finite) :
    Del G (evAlgO ord lst Γ Tr τ c x) (evAlgO ord lst Γ Tr τ c' x) := by
  have hfin' := hfin.subset (occSet_cut_sub hcut x)
  have hsort := (Finset.sortedLT_sort (times Γ Tr τ c x)).pairwise
  have hc' : evAlgO ord lst Γ Tr τ c' x =
      (times Γ Tr τ c x).sort.flatMap (evAtO ord lst Γ Tr τ c') := by
    unfold evAlgO
    refine flatMap_sort_sub _ _ hsort (fun p hp => by
      rw [Finset.mem_sort]; exact times_cut_sub hcut hfin hp) _ fun p hp hpn => ?_
    rw [Finset.mem_sort] at hp
    have hpx := times_le hp
    unfold evAtO
    have h1 : Tr.filter (fun f => τ f = p) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun f hf => hpn ?_
      rw [mem_filter] at hf
      rw [mem_times hfin']
      exact Or.inl ⟨f, hf.1, by rw [hf.2]; exact hpx, hf.2⟩
    rw [h1, lst_empty hlst, List.map_nil, List.nil_append]
    refine List.flatMap_eq_nil_iff.2 fun r _ => ?_
    rw [List.replicate_eq_nil_iff]
    by_contra hne
    apply hpn
    rw [mem_times hfin']
    have hm := cv_ne_zero_mem hne
    exact Or.inr ⟨hpx, ord r, hm, by rwa [cv_eq_of_mem hm] at hne⟩
  rw [hc']
  unfold evAlgO
  have := del_walk (ord := ord) (G := G) hlst hA hcut x (times Γ Tr τ c x).sort [] [] hsort
    (fun p hp => times_le ((Finset.mem_sort _).1 hp)) Del.nil (fun f hf hfx => Or.inr (by
      rw [Finset.mem_sort, mem_times hfin]; exact Or.inl ⟨f, hf, hfx, rfl⟩))
  simpa using this

variable (G ord lst Γ Tr τ) in
/-- The state at time `p` with occurrence order `ord` (re-exported for readability). -/
lemma stAtO_cut (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hA : DeadlineOK G Tr τ A)
    (hcut : CutAt Γ A c c') (K : ℕ) {x : ℝ} (hfin : (occSet Γ c x).Finite) :
    stAtO ord lst Γ Tr τ G K c x = stAtO ord lst Γ Tr τ G K c' x :=
  run_eq_of_del K (del_evAlgO hlst hA hcut hfin)

lemma evAlgO_max' {c : E × ℝ → ℕ} {x : ℝ} (hfin : (occSet Γ c x).Finite)
    (ht : (times Γ Tr τ c x).Nonempty) :
    evAlgO ord lst Γ Tr τ c ((times Γ Tr τ c x).max' ht) = evAlgO ord lst Γ Tr τ c x := by
  have hle : (times Γ Tr τ c x).max' ht ≤ x := times_le (Finset.max'_mem _ ht)
  have htt : times Γ Tr τ c ((times Γ Tr τ c x).max' ht) = times Γ Tr τ c x := by
    rw [times_filter hfin hle]
    exact Finset.filter_true_of_mem fun p hp => Finset.le_max' _ _ hp
  unfold evAlgO
  rw [htt]

lemma evAlgO_empty {c : E × ℝ → ℕ} {x : ℝ} (ht : times Γ Tr τ c x = ∅) :
    evAlgO ord lst Γ Tr τ c x = [] := by
  unfold evAlgO; rw [ht]; simp

/-- **The first meeting time is the same for the full and the cut counts.** -/
theorem meetTO_cut (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hA : DeadlineOK G Tr τ A)
    (hcut : CutAt Γ A c c') (K : ℕ) (qc : ℝ) (hf : ∀ y, (occSet Γ c y).Finite) (x : ℝ)
    (h0 : ¬Meet G K qc PState.empty) :
    ((meetTO ord lst Γ Tr τ G K qc c x).Nonempty ↔
        (meetTO ord lst Γ Tr τ G K qc c' x).Nonempty) ∧
      ∀ (h : (meetTO ord lst Γ Tr τ G K qc c x).Nonempty)
        (h' : (meetTO ord lst Γ Tr τ G K qc c' x).Nonempty),
        (meetTO ord lst Γ Tr τ G K qc c x).min' h =
          (meetTO ord lst Γ Tr τ G K qc c' x).min' h' := by
  have hf' : ∀ y, (occSet Γ c' y).Finite := fun y => (hf y).subset (occSet_cut_sub hcut y)
  have hst : ∀ y, stAtO ord lst Γ Tr τ G K c y = stAtO ord lst Γ Tr τ G K c' y :=
    fun y => stAtO_cut G ord lst Γ Tr τ hlst hA hcut K (hf y)
  have hsub : meetTO ord lst Γ Tr τ G K qc c' x ⊆ meetTO ord lst Γ Tr τ G K qc c x := by
    intro p hp
    unfold meetTO at hp ⊢
    rw [mem_filter] at hp ⊢
    exact ⟨times_cut_sub hcut (hf x) hp.1, by rw [hst]; exact hp.2⟩
  -- every meeting time of `c` is ≥ some meeting time of `c'`; in particular the minimum is one.
  have key : ∀ p ∈ meetTO ord lst Γ Tr τ G K qc c x,
      ∃ q ∈ meetTO ord lst Γ Tr τ G K qc c' x, q ≤ p := by
    intro p hp
    unfold meetTO at hp
    rw [mem_filter] at hp
    have hpx := times_le hp.1
    by_cases ht : (times Γ Tr τ c' p).Nonempty
    · set q := (times Γ Tr τ c' p).max' ht
      have hqp : q ≤ p := times_le (Finset.max'_mem _ ht)
      have hqx : q ∈ times Γ Tr τ c' x := by
        have hsubt : times Γ Tr τ c' p ⊆ times Γ Tr τ c' x := by
          rw [times_filter (Tr := Tr) (τ := τ) (hf' x) hpx]; exact filter_subset _ _
        exact hsubt (Finset.max'_mem _ ht)
      refine ⟨q, ?_, hqp⟩
      unfold meetTO
      rw [mem_filter]
      refine ⟨hqx, ?_⟩
      have : stAtO ord lst Γ Tr τ G K c' q = stAtO ord lst Γ Tr τ G K c' p := by
        unfold stAtO; rw [evAlgO_max' (hf' p) ht]
      rw [this, ← hst]; exact hp.2
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at ht
      apply h0
      have := hp.2
      rw [hst] at this
      unfold stAtO at this
      rwa [evAlgO_empty ht] at this
  refine ⟨⟨fun ⟨p, hp⟩ => (key p hp).elim fun q hq => ⟨q, hq.1⟩,
    fun ⟨p, hp⟩ => ⟨p, hsub hp⟩⟩, fun h h' => ?_⟩
  apply le_antisymm
  · exact Finset.min'_le _ _ (hsub (Finset.min'_mem _ h'))
  · obtain ⟨q, hq, hqle⟩ := key _ (Finset.min'_mem _ h)
    exact (Finset.min'_le _ _ hq).trans hqle

/-- **The stopping identity, per configuration.** The faithful uncapped selection of `c` and of its
cut `c'` have the same pass forest at every index. -/
theorem forest_selListAllO_cut (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hA : DeadlineOK G Tr τ A)
    (hcut : CutAt Γ A c c') (K : ℕ) (qc : ℝ) (hf : ∀ y, (occSet Γ c y).Finite) (i : ℕ) :
    forest G i (selListAllO ord lst lst G K qc Γ Tr τ c) =
      forest G i (selListAllO ord lst lst G K qc Γ Tr τ c') := by
  by_cases h0 : Meet G K qc PState.empty
  · unfold selListAllO selListO
    simp only [ite_eq_left h0]
    split_ifs <;> rfl
  have hM := fun x => meetTO_cut (ord := ord) hlst hA hcut K qc hf x h0
  have hex : (∃ n : ℕ, (meetTO ord lst Γ Tr τ G K qc c ((n : ℝ) + 1)).Nonempty) ↔
      (∃ n : ℕ, (meetTO ord lst Γ Tr τ G K qc c' ((n : ℝ) + 1)).Nonempty) :=
    exists_congr fun n => (hM _).1
  unfold selListAllO
  by_cases he : ∃ n : ℕ, (meetTO ord lst Γ Tr τ G K qc c ((n : ℝ) + 1)).Nonempty
  · have he' := hex.1 he
    rw [dite_eq_left he, dite_eq_left he']
    have hfind : Nat.find he = Nat.find he' := Nat.find_congr' (fun {n} => (hM _).1)
    rw [hfind]
    set y : ℝ := ((Nat.find he' : ℕ) : ℝ) + 1
    have hy : (meetTO ord lst Γ Tr τ G K qc c y).Nonempty := by
      have := Nat.find_spec he; rw [hfind] at this; exact this
    have hy' : (meetTO ord lst Γ Tr τ G K qc c' y).Nonempty := (hM y).1.1 hy
    unfold selListO
    rw [ite_eq_right h0, ite_eq_right h0, dite_eq_left hy, dite_eq_left hy', (hM y).2 hy hy']
    exact forest_eq_of_del (del_evAlgO hlst hA hcut (hf _)) i
  · rw [dite_eq_right he, dite_eq_right (fun h => he (hex.2 h))]

/-- The step kernel depends on the event list only through its pass forests. -/
lemma liftF_congr {p : ℝ} (P : ForestKernel G p) {l l' : List (Event E)} {i : ℕ}
    (h : forest G i l = forest G i l') : liftF P l i = liftF P l' i := by
  unfold liftF
  have key : ∀ (F F' : Finset E), F = F' → ∀ (hl : ∀ e ∈ F, (G.ends e).1 ≠ (G.ends e).2)
      (hl' : ∀ e ∈ F', (G.ends e).1 ≠ (G.ends e).2)
      (hf : F.card + compCount G F = Fintype.card V)
      (hf' : F'.card + compCount G F' = Fintype.card V),
      liftLaw G (cq_surj G F) (cq_fib G F) hl hf (P.law F) =
        liftLaw G (cq_surj G F') (cq_fib G F') hl' hf' (P.law F') := by
    rintro F _ rfl _ _ _ _; rfl
  exact key _ _ h _ _ _ _

lemma kerL_congr {p : ℝ} (K : ℕ) (P : ForestKernel G p) {l l' : List (Event E)}
    (h : ∀ i, forest G i l = forest G i l') (S : Set (Finset E)) : kerL K P l S = kerL K P l' S := by
  unfold kerL
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [liftF_congr P (h i)]

/-- **The stopping identity at the kernel level.** -/
theorem kerL_selListAllO_cut (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hA : DeadlineOK G Tr τ A)
    (hcut : CutAt Γ A c c') (K : ℕ) (qc : ℝ) (hf : ∀ y, (occSet Γ c y).Finite) {p : ℝ}
    (P : ForestKernel G p) (S : Set (Finset E)) :
    kerL K P (selListAllO ord lst lst G K qc Γ Tr τ c) S =
      kerL K P (selListAllO ord lst lst G K qc Γ Tr τ c') S :=
  kerL_congr K P (forest_selListAllO_cut hlst hA hcut K qc hf) S

end Stop

/-! ### Part C: the paper's cells (§8.2, Lemma 8.3) as cells of the grid `gridSet A D` -/

section Cells

/-- **The `i`-th cell endpoint of the §8.2 generation** for an edge with scale `A = L/τ_e`:
`A k/(2^r 2D)` with `r = i / D`, `k = 2D − (i mod D)` (so `i = 0` is the endpoint `A` itself,
and the endpoints decrease with `i`, running through every `r ≥ 0`, `D < k ≤ 2D`). -/
def paperPt (A : ℝ) (D : ℕ) (i : ℕ) : ℝ := gridPt A D ((i / D : ℕ) : ℤ) (2 * D - i % D)

variable {A : ℝ} {D : ℕ}

lemma paperPt_mem (hD : 0 < D) (i : ℕ) : paperPt A D i ∈ gridSet A D :=
  ⟨_, _, by have := Nat.mod_lt i hD; omega, by omega, rfl⟩

lemma paperPt_jm (hD : 0 < D) (j m : ℕ) (hm : m < D) :
    paperPt A D (j * D + m) = A / (2 ^ j * (2 * D)) * (2 * D - m) := by
  have h1 : (j * D + m) / D = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hm, zero_add]
  have h2 : (j * D + m) % D = m := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  unfold paperPt gridPt
  rw [h1, h2, zpow_natCast, Nat.cast_sub (by omega)]
  push_cast
  ring

lemma paperPt_decomp (hD : 0 < D) (i : ℕ) :
    paperPt A D i = A / (2 ^ (i / D) * (2 * D)) * (2 * D - (i % D : ℕ)) := by
  conv_lhs => rw [← Nat.div_add_mod' i D]
  exact paperPt_jm hD _ _ (Nat.mod_lt i hD)

/-- **Consecutive endpoints differ by the cell length** `A/(2^r 2D)`. -/
lemma paperPt_sub (hD : 0 < D) (i : ℕ) :
    paperPt A D i - paperPt A D (i + 1) = A / (2 ^ (i / D) * (2 * D)) := by
  set j := i / D
  set m := i % D
  have hm : m < D := Nat.mod_lt i hD
  have hi : i = j * D + m := (Nat.div_add_mod' i D).symm
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  rw [hi]
  rcases Nat.lt_or_ge (m + 1) D with h | h
  · rw [show j * D + m + 1 = j * D + (m + 1) by ring, paperPt_jm hD j m hm,
      paperPt_jm hD j (m + 1) h]
    push_cast; ring
  · have hmD : m + 1 = D := by omega
    rw [show j * D + m + 1 = (j + 1) * D + 0 by rw [← hmD]; ring, paperPt_jm hD j m hm,
      paperPt_jm hD (j + 1) 0 hD]
    have hmr : (m : ℝ) = D - 1 := by
      have : ((m + 1 : ℕ) : ℝ) = D := by exact_mod_cast hmD
      push_cast at this; linarith
    rw [hmr, pow_succ]
    field_simp
    ring

lemma paperPt_strictAnti (hA : 0 < A) (hD : 0 < D) : StrictAnti (paperPt A D) := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  have := paperPt_sub (A := A) hD i
  have hpos : 0 < A / (2 ^ (i / D) * (2 * D)) := by
    have : (0 : ℝ) < D := by exact_mod_cast hD
    positivity
  linarith

lemma paperPt_le (hA : 0 < A) (hD : 0 < D) (i : ℕ) : paperPt A D i ≤ A := by
  rw [paperPt_decomp hD]
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : (1 : ℝ) ≤ 2 ^ (i / D) := one_le_pow₀ (by norm_num)
  have hm : (0 : ℝ) ≤ ((i % D : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ A * (2 * D))]

/-- **Every grid point of `gridSet A D` up to `A` is a paper endpoint** (so the paper's cells are
exactly the cells of `gridSet A D` ending at times `≤ A`). -/
lemma exists_paperPt (hA : 0 < A) (hD : 0 < D) {p : ℝ} (hp : p ∈ gridSet A D) (hpA : p ≤ A) :
    ∃ i, paperPt A D i = p := by
  obtain ⟨r, k, hk1, hk2, rfl⟩ := hp
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hkr : (D : ℝ) < k := by exact_mod_cast hk1
  have hr : 0 ≤ r := by
    by_contra hr
    push Not at hr
    have h1 : (2 : ℝ) ^ r ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (0 : ℝ) < 2 ^ r := zpow_pos (by norm_num) r
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at h1
    unfold gridPt at hpA
    rw [div_le_iff₀ (by positivity)] at hpA
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ A * (2 * D))]
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  refine ⟨j * D + (2 * D - k), ?_⟩
  rw [paperPt_jm hD j _ (by omega)]
  unfold gridPt
  rw [zpow_natCast, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The previous grid point of a paper endpoint is the next paper endpoint.** -/
lemma prevPt_paperPt (hA : 0 < A) (hD : 1 ≤ D) (i : ℕ) :
    LowCell.prevPt (gridSet A D) (paperPt A D i) = paperPt A D (i + 1) := by
  have hD0 : 0 < D := hD
  have hgrid := isGrid_gridSet hA hD
  have hanti := paperPt_strictAnti hA hD0
  have hpos : 0 < paperPt A D i := hgrid.pos _ (paperPt_mem hD0 i)
  obtain ⟨hm, hlt, hmax⟩ := LowCell.prevPt_spec hgrid hpos
  apply le_antisymm
  · obtain ⟨i', hi'⟩ := exists_paperPt hA hD0 hm (hlt.le.trans (paperPt_le hA hD0 i))
    rw [← hi'] at hlt ⊢
    have : i < i' := (StrictAnti.lt_iff_gt hanti).1 hlt
    exact hanti.antitone (by omega)
  · exact hmax _ (paperPt_mem hD0 _) (hanti (Nat.lt_succ_self i))

/-- The §8.2 cell means: the cell `i` of edge `a` (dyadic level `r = i / D`) has mean
`c_a (L/τ_e) 2^{−r−1}/D` — the per-edge total `Pois(c_a L/τ_e)` times the cell probability
`cellProb` of Lemma 8.3 (`paperMean_eq_cellProb`). -/
def paperMean {E : Type*} (cap A : E → ℝ) (D : ℕ) (a : E) (i : ℕ) : ℝ≥0 :=
  Real.toNNReal (cap a * A a * ((1 / 2 : ℝ) ^ (i / D + 1) / D))

lemma paperMean_eq_cellProb {E : Type*} (cap A : E → ℝ) (D : ℕ) (a : E) (i R : ℕ)
    (hR : i / D < R) (k : Fin D) :
    paperMean cap A D a i = Real.toNNReal (cap a * A a * cellProb R D (some (⟨i / D, hR⟩, k))) := by
  simp [paperMean, cellProb]

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- **The mean of every paper cell under the all-cells law with the paper's grids.** -/
lemma cellMean_paperPt (cap A : E → ℝ) (hA : ∀ a, 0 < A a) (hD : 1 ≤ D) (a : E) (i : ℕ) :
    cellMean (fun b => gridSet (A b) D) cap (a, paperPt (A a) D i) = paperMean cap A D a i := by
  have hD0 : 0 < D := hD
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  unfold cellMean paperMean
  simp only [paperPt_mem hD0 i, ite_true]
  rw [prevPt_paperPt (hA a) hD i, paperPt_sub hD0 i]
  congr 1
  rw [pow_succ, one_div_pow]
  field_simp

lemma coe_paperMean (cap A : E → ℝ) (D : ℕ) (hD : 0 < D) (a : E) (hca : 0 ≤ cap a * A a) (i : ℕ) :
    (paperMean cap A D a i : ℝ≥0∞) =
      ENNReal.ofReal (cap a * A a) * ((2⁻¹ : ℝ≥0∞) ^ (i / D + 1) / D) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  show ENNReal.ofReal _ = _
  rw [ENNReal.ofReal_mul hca, ENNReal.ofReal_div_of_pos hDr, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_natCast, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- **The paper's cell means of one edge sum to its total mean** `c_a A_a` (`= L c_a/τ_e`). -/
lemma hasSum_paperMean (cap A : E → ℝ) (D : ℕ) (hD : 0 < D) (a : E) (hca : 0 ≤ cap a * A a) :
    HasSum (paperMean cap A D a) (Real.toNNReal (cap a * A a)) := by
  have : NeZero D := ⟨hD.ne'⟩
  rw [← ENNReal.hasSum_coe, ENNReal.summable.hasSum_iff]
  simp_rw [coe_paperMean cap A D hD a hca]
  rw [ENNReal.tsum_mul_left]
  show _ = ENNReal.ofReal _
  suffices h : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i / D + 1) / D = 1 by rw [h, mul_one]
  rw [← (Nat.divModEquiv D).symm.tsum_eq]
  have hdiv : ∀ p : ℕ × Fin D, ((Nat.divModEquiv D).symm p) / D = p.1 := by
    rintro ⟨j, k⟩
    show (j * D + k) / D = j
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt k.2, zero_add]
  simp_rw [hdiv]
  rw [ENNReal.tsum_prod (f := fun (j : ℕ) (_ : Fin D) => (2⁻¹ : ℝ≥0∞) ^ (j + 1) / D)]
  have hD' : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  have hinner : ∀ j : ℕ, ∑' _k : Fin D, (2⁻¹ : ℝ≥0∞) ^ (j + 1) / D = (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
    intro j
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_div_cancel hD' (ENNReal.natCast_ne_top D)]
  simp_rw [hinner, pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **The per-edge total of the paper counts is `Pois(c_a A_a)`** (countable superposition): with
`A_a = L/τ_e` this is the §8.2 count `Pois(L c_a/κ_f)` of Lemma 8.2. -/
theorem paper_total_law (cap A : E → ℝ) (D : ℕ) (hD : 0 < D) (a : E) (hca : 0 ≤ cap a * A a)
    (k : ℕ) :
    LowCell.poisProd (paperMean cap A D a) {ω | LowCell.total ω = k} =
      poisPMF (Real.toNNReal (cap a * A a)) k :=
  LowCell.total_apply (hasSum_paperMean cap A D hD a hca) k

/-- Reading the paper's cells: `(a, i) ↦` the count of the cell of `a` ending at `paperPt (A a) D i`. -/
def readP (A : E → ℝ) (D : ℕ) (c : E × ℝ → ℕ) : E → ℕ → ℕ := fun a i => c (a, paperPt (A a) D i)

lemma idxP_injective {A : E → ℝ} (hA : ∀ a, 0 < A a) (hD : 0 < D) :
    Function.Injective fun q : E × ℕ => (q.1, paperPt (A q.1) D q.2) := by
  rintro ⟨a, i⟩ ⟨a', i'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [(paperPt_strictAnti (hA a) hD).injective h2]

lemma measurable_readP (A : E → ℝ) (D : ℕ) : Measurable (readP A D) := by
  unfold readP
  fun_prop

/-- **Restriction lemma (Lemma 8.3 in law form).** With the paper's per-edge grids
`Γ a = gridSet (A a) D` (`A a = L/τ_e`), the marginal of the all-cells law on the paper's cells
(those of `a` ending at times `≤ A a`, i.e. `A a k/(2^r 2D)`, `r ≥ 0`, `D < k ≤ 2D`) is the
product of independent Poisson counts with the §8.2 means `paperMean` — the cell counts of
Lemma 8.3. -/
theorem cellLaw_map_readP (cap A : E → ℝ) (hA : ∀ a, 0 < A a) (hD : 1 ≤ D) :
    (cellLaw (fun b => gridSet (A b) D) cap).map (readP A D) =
      TZero.lowLaw (paperMean cap A D) := by
  have hD0 : 0 < D := hD
  have hcomp : readP A D = (Function.curry : (E × ℕ → ℕ) → E → ℕ → ℕ) ∘
      (fun (ω : E × ℝ → ℕ) (q : E × ℕ) => ω (q.1, paperPt (A q.1) D q.2)) := rfl
  have m1 : Measurable fun (ω : E × ℝ → ℕ) (q : E × ℕ) => ω (q.1, paperPt (A q.1) D q.2) := by
    fun_prop
  have mc : Measurable (Function.curry : (E × ℕ → ℕ) → E → ℕ → ℕ) :=
    (MeasurableEquiv.curry E ℕ ℕ).measurable
  rw [hcomp, ← Measure.map_map mc m1]
  unfold cellLaw
  rw [Measure.map_infinitePi_infinitePi_of_inj (idxP_injective hA hD0)]
  have hm : (fun q : E × ℕ => (poisPMF (cellMean (fun b => gridSet (A b) D) cap
      (q.1, paperPt (A q.1) D q.2))).toMeasure) =
      fun q => (poisPMF (paperMean cap A D q.1 q.2)).toMeasure := by
    funext q; rw [cellMean_paperPt cap A hA hD]
  rw [hm]
  have hc := Measure.infinitePi_map_curry
    (fun (a : E) (i : ℕ) => (poisPMF (paperMean cap A D a i)).toMeasure)
  rw [MeasurableEquiv.coe_curry] at hc
  rw [hc, Measure.infinitePi_eq_pi]
  rfl

/-- The paper counts are almost surely finitely supported. -/
lemma lowLaw_paper_finSupp_compl (cap A : E → ℝ) (hD : 0 < D) (hca : ∀ a, 0 ≤ cap a * A a) :
    TZero.lowLaw (paperMean cap A D) (FinSuppᶜ) = 0 := by
  have hsub : (FinSuppᶜ : Set (E → ℕ → ℕ)) ⊆
      ⋃ a, (fun ωL : E → ℕ → ℕ => ωL a) ⁻¹' {x | LowCell.total x = ⊤} := by
    intro ωL hωL
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists] at hcon
    apply hωL
    choose N hN using fun a => eventually_zero_of_total_ne_top (hcon a)
    refine ⟨Finset.univ.sup N, fun a i hi => hN a i ?_⟩
    exact le_trans (Finset.le_sup (Finset.mem_univ a)) hi
  refine measure_mono_null hsub (measure_iUnion_null fun a => ?_)
  unfold TZero.lowLaw
  exact Measure.pi_eval_preimage_null _ (LowCell.total_finite (hasSum_paperMean cap A D hD a (hca a)))

/-- **Placing the paper counts on the cells**: the count of the cell of `a` ending at
`paperPt (A a) D i` is `n a i`; every other cell is empty. -/
def embP (A : E → ℝ) (D : ℕ) (n : E → ℕ → ℕ) : E × ℝ → ℕ := fun q =>
  if h : ∃ i, paperPt (A q.1) D i = q.2 then n q.1 (Nat.find h) else 0

/-- **Reading then placing the paper cells is the cut of the counts at the deadlines.** -/
lemma cutAt_embP_readP (A : E → ℝ) (hA : ∀ a, 0 < A a) (hD : 0 < D) (c : E × ℝ → ℕ) :
    CutAt (fun b => gridSet (A b) D) A c (embP A D (readP A D c)) := by
  intro a p
  by_cases hp : p ∈ gridSet (A a) D
  · rw [cv_eq_of_mem (Γ := fun b => gridSet (A b) D) hp,
      cv_eq_of_mem (Γ := fun b => gridSet (A b) D) hp]
    unfold embP
    by_cases hpA : p ≤ A a
    · have h : ∃ i, paperPt (A a) D i = p := exists_paperPt (hA a) hD hp hpA
      rw [ite_eq_left hpA, dite_eq_left h]
      unfold readP
      rw [Nat.find_spec h]
    · have h : ¬∃ i, paperPt (A a) D i = p := by
        rintro ⟨i, rfl⟩; exact hpA (paperPt_le (hA a) hD i)
      rw [ite_eq_right hpA, dite_eq_right h]
  · simp [cv, hp]

end Cells

/-! ### Part D: the step law as the §8.2 counts pushed through the selection -/

section Law

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) {G : Multigraph V E} {K : ℕ} {lst : Finset E → List E}
  (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- The paper's per-edge grids `gridSet (A a) (1024K)` have the mesh used by the step. -/
lemma paper_grid_ok (hK : 1 ≤ K) {A : E → ℝ} (hA : ∀ a, 0 < A a) (a : E) :
    IsGrid (1 / (1024 * (K : ℝ) + 1)) (gridSet (A a) (1024 * K)) := by
  have h := isGrid_gridSet (A := A a) (hA a) (D := 1024 * K) (by omega)
  rwa [show ((1024 * K : ℕ) : ℝ) = 1024 * (K : ℝ) by push_cast; ring] at h

include hlst in
/-- **The stopping identity at the level of the step law.** For the faithful step with the paper's
per-edge grids `gridSet (A a) (1024K)`, initial trees `Tr`, tree times `τ`, and deadlines `A`
satisfying `DeadlineOK` (every edge's endpoints are joined by the initial-tree edges introduced by
`A a`), the step law is the law obtained by drawing the §8.2 counts — independent Poisson counts
on the paper's cells `(a, i)` with means `paperMean` (`lowLaw`), i.e. per-edge totals
`Pois(c_a A_a)` split by the cell probabilities — placing them on their cells (`embP`) and running
the same selection. -/
theorem algLawSO_eq_paper (hK : 1 ≤ K) (A : E → ℝ) (hA : ∀ a, 0 < A a) (qc : ℝ) (Tr : Finset E)
    (τ : E → ℝ) (hdl : DeadlineOK G Tr τ A) {p : ℝ} (P : ForestKernel G p) (S : Set (Finset E)) :
    (algLawSO σ lst hK (paper_grid_ok hK hA) qc Tr τ P).μ S =
      ∫⁻ n, kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc
          (fun b => gridSet (A b) (1024 * K)) Tr τ (embP A (1024 * K) n)) S
        ∂(TZero.lowLaw (paperMean G.cap A (1024 * K))) := by
  have hD : 1 ≤ 1024 * K := by omega
  have hD0 : 0 < 1024 * K := hD
  set Γ : E → Set ℝ := fun b => gridSet (A b) (1024 * K)
  rw [algLawSO_apply σ hlst hK (paper_grid_ok hK hA) qc Tr τ P S]
  -- almost surely finitely many nonempty cells below every horizon
  have hfin : ∀ᵐ c ∂(cellLaw Γ G.cap), ∀ y, (occSet Γ c y).Finite := by
    have h := ae_all_iff.2 fun n : ℕ => ae_occSet_finite (paper_grid_ok hK hA) (mesh_lt_one hK)
      G.cap_nonneg (x := (n : ℝ) + 1) (by positivity)
    filter_upwards [h] with c hc
    exact occSet_finite_of_nat hc
  have h1 : (fun c => kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc Γ Tr τ c) S)
      =ᵐ[cellLaw Γ G.cap] fun c => kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc
        Γ Tr τ (embP A (1024 * K) (readP A (1024 * K) c))) S := by
    filter_upwards [hfin] with c hc
    exact kerL_selListAllO_cut hlst hdl (cutAt_embP_readP A hA hD0 c) K qc hc P S
  rw [lintegral_congr_ae h1]
  have hmeas := measurable_readP (E := E) A (1024 * K)
  have hmap := cellLaw_map_readP G.cap A hA hD
  have hF : AEMeasurable (fun n => kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc
      Γ Tr τ (embP A (1024 * K) n)) S) (TZero.lowLaw (paperMean G.cap A (1024 * K))) :=
    aemeasurable_of_countable finSupp_countable
      (lowLaw_paper_finSupp_compl G.cap A hD0 fun a => mul_nonneg (G.cap_nonneg a) (hA a).le) _
  rw [← hmap] at hF ⊢
  rw [lintegral_map' hF hmeas.aemeasurable]

end Law

/-! ### The cut law for an arbitrary grid (the formal tower's grid `gridSet 1 (1024K)`) -/

section CutLaw

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) {G : Multigraph V E} {K : ℕ} {lst : Finset E → List E}
  (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- The counts cut at the deadlines `A`: cells of `a` ending after `A a` are emptied. -/
def cutF (A : E → ℝ) (c : E × ℝ → ℕ) : E × ℝ → ℕ := fun q => if q.2 ≤ A q.1 then c q else 0

lemma cutAt_cutF (Γ : E → Set ℝ) (A : E → ℝ) (c : E × ℝ → ℕ) : CutAt Γ A c (cutF A c) := by
  intro a p
  unfold cv cutF
  split_ifs <;> rfl

include hlst in
/-- **The stopping identity for any grid** (in particular the formal tower's `gridSet 1 (1024K)`):
the step law only reads the cells of each edge `a` ending at times `≤ A a`. -/
theorem algLawSO_eq_cut (hK : 1 ≤ K) {Γ : E → Set ℝ}
    (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (A : E → ℝ) (qc : ℝ) (Tr : Finset E)
    (τ : E → ℝ) (hdl : DeadlineOK G Tr τ A) {p : ℝ} (P : ForestKernel G p) (S : Set (Finset E)) :
    (algLawSO σ lst hK hΓ qc Tr τ P).μ S =
      ∫⁻ c, kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc Γ Tr τ (cutF A c)) S
        ∂(cellLaw Γ G.cap) := by
  rw [algLawSO_apply σ hlst hK hΓ qc Tr τ P S]
  have hfin : ∀ᵐ c ∂(cellLaw Γ G.cap), ∀ y, (occSet Γ c y).Finite := by
    have h := ae_all_iff.2 fun n : ℕ => ae_occSet_finite hΓ (mesh_lt_one hK)
      G.cap_nonneg (x := (n : ℝ) + 1) (by positivity)
    filter_upwards [h] with c hc
    exact occSet_finite_of_nat hc
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with c hc
  exact kerL_selListAllO_cut hlst hdl (cutAt_cutF Γ A c) K qc hc P S

end CutLaw

/-! ### Part E: Lemma 7.2 grouping, and the deadline as the path-minimum time -/

section Group

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E)

/-- The comparison key of a tree edge: priority, then identifier. -/
def tieKey (w : E → ℝ) (ι : E → ℕ) (f : E) : ℝ ×ₗ ℕ := toLex (w f, ι f)

/-- **Lemma 7.2's choice `f(e)`**: a tree edge on the `T`-path of `e` attaining the path minimum
of the priorities `w`, ties broken by the identifiers `ι`; `none` when the path is empty (a
self-loop). -/
def pathMinSel (w : E → ℝ) (ι : E → ℕ) (T : Finset E) (e : E) : Option E :=
  if h : (pathSet (G := G) T (G.ends e).1 (G.ends e).2).Nonempty then
    some (Classical.choose ((pathSet (G := G) T (G.ends e).1 (G.ends e).2).exists_min_image
      (tieKey w ι) h))
  else none

/-- **The group `E_f`**: the edges whose chosen path-minimum tree edge is `f`. -/
def group (w : E → ℝ) (ι : E → ℕ) (T : Finset E) (f : E) : Finset E :=
  univ.filter fun e => pathMinSel G w ι T e = some f

/-- The group's total capacity `W_f`. -/
def groupCap (c w : E → ℝ) (ι : E → ℕ) (T : Finset E) (f : E) : ℝ :=
  ∑ e ∈ group G w ι T f, c e

variable {G} {w : E → ℝ} {ι : E → ℕ} {T : Finset E}

lemma tieKey_le_iff {f g : E} :
    tieKey w ι f ≤ tieKey w ι g ↔ w f < w g ∨ (w f = w g ∧ ι f ≤ ι g) :=
  Prod.Lex.toLex_le_toLex

lemma pathMinSel_spec {e f : E} (h : pathMinSel G w ι T e = some f) :
    f ∈ pathSet (G := G) T (G.ends e).1 (G.ends e).2 ∧
      ∀ g ∈ pathSet (G := G) T (G.ends e).1 (G.ends e).2, tieKey w ι f ≤ tieKey w ι g := by
  unfold pathMinSel at h
  split_ifs at h with hne
  · rw [Option.some.injEq] at h
    subst h
    exact Classical.choose_spec ((pathSet (G := G) T (G.ends e).1 (G.ends e).2).exists_min_image
      (tieKey w ι) hne)

/-- **The defining properties of the choice** (with injective identifiers it is determined by
them): `f(e)` lies on the path, has minimum priority there, and the least identifier among the
path edges of that priority. -/
theorem pathMinSel_eq_some_iff (hι : Function.Injective ι) {e f : E} :
    pathMinSel G w ι T e = some f ↔
      f ∈ pathSet (G := G) T (G.ends e).1 (G.ends e).2 ∧
        ∀ g ∈ pathSet (G := G) T (G.ends e).1 (G.ends e).2, w f ≤ w g ∧ (w g = w f → ι f ≤ ι g) := by
  constructor
  · intro h
    obtain ⟨hf, hmin⟩ := pathMinSel_spec h
    refine ⟨hf, fun g hg => ?_⟩
    rcases tieKey_le_iff.1 (hmin g hg) with h1 | ⟨h1, h2⟩
    · exact ⟨h1.le, fun h3 => absurd h3 (ne_of_gt h1)⟩
    · exact ⟨h1.le, fun _ => h2⟩
  · rintro ⟨hf, hmin⟩
    have hne : (pathSet (G := G) T (G.ends e).1 (G.ends e).2).Nonempty := ⟨f, hf⟩
    unfold pathMinSel
    rw [dite_eq_left hne, Option.some.injEq]
    set f0 := Classical.choose ((pathSet (G := G) T (G.ends e).1 (G.ends e).2).exists_min_image
      (tieKey w ι) hne)
    obtain ⟨hf0, hmin0⟩ := Classical.choose_spec
      ((pathSet (G := G) T (G.ends e).1 (G.ends e).2).exists_min_image (tieKey w ι) hne)
    have h1 : tieKey w ι f0 ≤ tieKey w ι f := hmin0 f hf
    have h2 : tieKey w ι f ≤ tieKey w ι f0 := by
      obtain ⟨hw, hid⟩ := hmin f0 hf0
      rcases lt_or_eq_of_le hw with hlt | heq
      · exact tieKey_le_iff.2 (Or.inl hlt)
      · exact tieKey_le_iff.2 (Or.inr ⟨heq, hid heq.symm⟩)
    have hk := le_antisymm h1 h2
    unfold tieKey at hk
    have := congrArg (fun x => (ofLex x).2) hk
    exact hι this

/-- The path of `e` is nonempty iff `e` is not a self-loop (for a forest joining its ends). -/
lemma pathSet_nonempty_iff (hT : G.IsForest T) {e : E}
    (hj : G.Joined T (G.ends e).1 (G.ends e).2) :
    (pathSet (G := G) T (G.ends e).1 (G.ends e).2).Nonempty ↔ (G.ends e).1 ≠ (G.ends e).2 := by
  constructor
  · rintro ⟨f, hf⟩ heq
    rw [pathSet, mem_filter] at hf
    exact hf.2 (by rw [heq]; exact joined_refl G _ _)
  · intro hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := joined_pathSet hT hj
    rw [hemp, joined_empty_iff] at this
    exact hne this

/-- **Every non-loop edge has a chosen tree edge** (for a forest joining all ends). -/
lemma pathMinSel_isSome_iff (hT : G.IsForest T) {e : E}
    (hj : G.Joined T (G.ends e).1 (G.ends e).2) :
    (pathMinSel G w ι T e).isSome ↔ (G.ends e).1 ≠ (G.ends e).2 := by
  rw [← pathSet_nonempty_iff hT hj]
  unfold pathMinSel
  split_ifs with h <;> simp [h]

lemma mem_group {e f : E} : e ∈ group G w ι T f ↔ pathMinSel G w ι T e = some f := by
  simp [group]

/-- The groups are pairwise disjoint. -/
lemma group_disjoint {f f' : E} (h : f ≠ f') : Disjoint (group G w ι T f) (group G w ι T f') := by
  rw [Finset.disjoint_left]
  intro e he he'
  rw [mem_group] at he he'
  rw [he] at he'
  exact h (Option.some.inj he')

/-- Groups are indexed by tree edges. -/
lemma mem_tree_of_mem_group {e f : E} (he : e ∈ group G w ι T f) : f ∈ T :=
  (mem_filter.1 (pathMinSel_spec (mem_group.1 he)).1).1

/-- **The groups partition the non-loop edges.** -/
theorem biUnion_group (hT : G.IsForest T) (hj : ∀ e, G.Joined T (G.ends e).1 (G.ends e).2) :
    T.biUnion (group G w ι T) = univ.filter fun e => (G.ends e).1 ≠ (G.ends e).2 := by
  ext e
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨f, -, he⟩
    rw [← pathMinSel_isSome_iff (w := w) (ι := ι) hT (hj e), mem_group.1 he]
    rfl
  · intro hne
    rw [← pathMinSel_isSome_iff (w := w) (ι := ι) hT (hj e), Option.isSome_iff_exists] at hne
    obtain ⟨f, hf⟩ := hne
    exact ⟨f, mem_tree_of_mem_group (mem_group.2 hf), mem_group.2 hf⟩

/-- **The chosen tree edge attains the path minimum** `τ_e = κ_{f(e)}` (paper's §7 `τ_e`,
`Section07.tau`, with priorities `κ = 2^R c`). -/
theorem tau_eq_of_mem_group (c : E → ℝ) (R : E → ℕ) {e f : E}
    (he : e ∈ group G (Section07.priorityWeight c R) ι T f) :
    Section07.tau G c T R e = ENNReal.ofReal (Section07.priorityWeight c R f) := by
  obtain ⟨hf, hmin⟩ := pathMinSel_spec (mem_group.1 he)
  unfold Section07.tau
  apply le_antisymm
  · exact (Finset.inf_le hf).trans_eq (Section07.kappa_eq R f)
  · refine Finset.le_inf fun g hg => ?_
    rw [Section07.kappa_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases tieKey_le_iff.1 (hmin g hg) with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le

variable (G) in
/-- **The connection time of `a`** in `Tr` with tree times `τ`: the least tree time `y` such that
the tree edges introduced by `y` join the endpoints of `a` (`1` if there is none). -/
def connT (Tr : Finset E) (τ : E → ℝ) (a : E) : ℝ :=
  if h : ((Tr.image τ).filter fun y =>
      G.Joined (Tr.filter fun f => τ f ≤ y) (G.ends a).1 (G.ends a).2).Nonempty then
    ((Tr.image τ).filter fun y =>
      G.Joined (Tr.filter fun f => τ f ≤ y) (G.ends a).1 (G.ends a).2).min' h
  else 1

lemma connT_set_nonempty {Tr : Finset E} {τ : E → ℝ} (hTr : Tr.Nonempty) {a : E}
    (hj : G.Joined Tr (G.ends a).1 (G.ends a).2) :
    ((Tr.image τ).filter fun y =>
      G.Joined (Tr.filter fun f => τ f ≤ y) (G.ends a).1 (G.ends a).2).Nonempty := by
  have hne : (Tr.image τ).Nonempty := hTr.image τ
  refine ⟨(Tr.image τ).max' hne, mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
  have : Tr.filter (fun f => τ f ≤ (Tr.image τ).max' hne) = Tr :=
    Finset.filter_true_of_mem fun f hf => le_max' _ _ (mem_image_of_mem τ hf)
  rw [this]; exact hj

end Group

section Deadline

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E}

/-- **The connection times are valid deadlines** when the initial trees join every edge's ends. -/
lemma deadlineOK_connT {Tr : Finset E} {τ : E → ℝ}
    (hj : ∀ a, G.Joined Tr (G.ends a).1 (G.ends a).2) : DeadlineOK G Tr τ (connT G Tr τ) := by
  intro a
  rcases Finset.eq_empty_or_nonempty Tr with hTr | hTr
  · subst hTr; simpa using hj a
  · have hne := connT_set_nonempty (τ := τ) hTr (hj a)
    unfold connT
    rw [dite_eq_left hne]
    exact (mem_filter.1 (min'_mem _ hne)).2

lemma connT_pos {Tr : Finset E} {τ : E → ℝ} (hτ : ∀ f ∈ Tr, 0 < τ f) (a : E) :
    0 < connT G Tr τ a := by
  unfold connT
  split_ifs with h
  · obtain ⟨f, hf, hfe⟩ := mem_image.1 (mem_filter.1 (min'_mem _ h)).1
    rw [← hfe]; exact hτ f hf
  · exact one_pos

/-- **For a forest the connection time is the largest tree time on the path.** -/
theorem connT_eq_of_path {Tr : Finset E} {τ : E → ℝ} (hT : G.IsForest Tr) {a f : E}
    (hj : G.Joined Tr (G.ends a).1 (G.ends a).2)
    (hf : f ∈ pathSet (G := G) Tr (G.ends a).1 (G.ends a).2)
    (hmax : ∀ g ∈ pathSet (G := G) Tr (G.ends a).1 (G.ends a).2, τ g ≤ τ f) :
    connT G Tr τ a = τ f := by
  have hfT : f ∈ Tr := (mem_filter.1 hf).1
  have hmem : τ f ∈ (Tr.image τ).filter fun y =>
      G.Joined (Tr.filter fun f => τ f ≤ y) (G.ends a).1 (G.ends a).2 :=
    mem_filter.2 ⟨mem_image_of_mem τ hfT,
      (joined_filter_iff_pathSet hT hj (fun g => τ g ≤ τ f)).2 hmax⟩
  unfold connT
  rw [dite_eq_left ⟨_, hmem⟩]
  apply le_antisymm (min'_le _ _ hmem)
  refine le_min' _ _ _ fun y hy => ?_
  have := (joined_filter_iff_pathSet hT hj (fun g => τ g ≤ y)).1 (mem_filter.1 hy).2
  exact this f hf

/-- **The deadline is `L/τ_e`.** With tree times `τ_f = 1024K/κ_f` (`timesU`) and a forest `Tr`
joining the ends of a non-loop edge `a`, the connection time of `a` is `1024K/κ_{f(a)}` for the
chosen path-minimum edge `f(a)` of Lemma 7.2, i.e. `L/τ_e` with `τ_e` the path minimum
(`Section07.tau`). -/
theorem connT_timesU (hpos : ∀ a, 0 < G.cap a) (K : ℕ) (ω : (E → ℕ) × (E → E)) {Tr : Finset E}
    (hT : G.IsForest Tr) {ι : E → ℕ} {a f : E} (hj : G.Joined Tr (G.ends a).1 (G.ends a).2)
    (hf : pathMinSel G (Section07.priorityWeight G.cap ω.1) ι Tr a = some f) :
    connT G Tr (timesU G.cap K ω) a = 1024 * K / Section07.priorityWeight G.cap ω.1 f ∧
      Section07.tau G G.cap Tr ω.1 a =
        ENNReal.ofReal (Section07.priorityWeight G.cap ω.1 f) := by
  obtain ⟨hfp, hmin⟩ := pathMinSel_spec hf
  have hw : ∀ g, 0 < Section07.priorityWeight G.cap ω.1 g := fun g => by
    unfold Section07.priorityWeight; have := hpos g; positivity
  refine ⟨?_, tau_eq_of_mem_group G.cap ω.1 (mem_group.2 hf)⟩
  rw [connT_eq_of_path hT hj hfp fun g hg => ?_]
  · rfl
  · show 1024 * (K : ℝ) / (2 ^ ω.1 g * G.cap g) ≤ 1024 * K / (2 ^ ω.1 f * G.cap f)
    have hle : Section07.priorityWeight G.cap ω.1 f ≤ Section07.priorityWeight G.cap ω.1 g := by
      rcases tieKey_le_iff.1 (hmin g hg) with h1 | ⟨h1, -⟩
      · exact h1.le
      · exact h1.le
    exact div_le_div_of_nonneg_left (by positivity) (hw f) hle

/-- The Kruskal pass is a forest. -/
lemma kruskal_isForest (H : Multigraph V E) (l : List E) : H.IsForest (kruskal H l) := by
  induction l using List.reverseRecOn with
  | nil => simp [kruskal, Multigraph.IsForest, compCount_empty]
  | append_singleton l e ih =>
    rw [kruskal_snoc]
    unfold kstepE
    split_ifs with hj
    · exact ih
    · have hnot : e ∉ kruskal H l := fun he => hj (joined_of_mem H he)
      have h1 := compCount_insert_of_not_joined (G := H) hj
      unfold Multigraph.IsForest at ih ⊢
      rw [card_insert_of_notMem hnot]
      omega

/-- The step's initial tree joins the ends of every edge listed in `ids`. -/
lemma mstSel_joined (H : Multigraph V E) (K : ℕ) {ids : List E} (hids : ∀ e, e ∈ ids)
    (ω : (E → ℕ) × (E → E)) (a : E) :
    H.Joined (mstSel H K ids ω) (H.ends a).1 (H.ends a).2 := by
  unfold mstSel
  rw [joined_kruskal]
  exact joined_of_mem H (by simp [hids a])

lemma mstSel_isForest (H : Multigraph V E) (K : ℕ) (ids : List E) (ω : (E → ℕ) × (E → E)) :
    H.IsForest (mstSel H K ids ω) := kruskal_isForest H _

end Deadline

/-! ### Part F: the step with the paper's per-edge grids -/

section PaperStep

variable {V : Type} {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Nonempty E]
variable (σ : E ≃ E) {G : Multigraph V E} {p : ℝ} {K : ℕ}
  (lst : Finset E → List E)

/-- The step's deadlines `A_a = L/τ_e`: the connection times of the initial tree `mstSel` with
tree times `1024K/κ`. -/
def paperA (H : Multigraph V E) (K : ℕ) (ids : List E) (ω : (E → ℕ) × (E → E)) : E → ℝ :=
  connT H (mstSel H K ids ω) (timesU H.cap K ω)

lemma paperA_pos (hK : 1 ≤ K) (hpos : ∀ a, 0 < G.cap a) (ids : List E) (ω : (E → ℕ) × (E → E))
    (a : E) : 0 < paperA G K ids ω a :=
  connT_pos (fun f _ => timesU_pos hK hpos ω f) a

lemma paperA_ok {ids : List E} (hids : ∀ e, e ∈ ids) (ω : (E → ℕ) × (E → E)) :
    DeadlineOK G (mstSel G K ids ω) (timesU G.cap K ω) (paperA G K ids ω) :=
  deadlineOK_connT (mstSel_joined G K hids ω)

/-- **The recursive step with the paper's §8.2 cells**: priorities and initial tree as in
`algOuterSel … mstSel`, but each edge `a` reads the grid `gridSet (L/τ_e) (1024K)` of §8.2, the
scale being its own deadline `paperA`. -/
def algOuterPaper (hK : 1 ≤ K) (hpos : ∀ a, 0 < G.cap a) (qc : ℝ) (ids : List E)
    (P : ForestKernel G p) : TreeLaw G :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  pmfMix (nuU G.cap hpos) (fun ω => algLawSO σ lst hK
    (paper_grid_ok hK (paperA_pos hK hpos ids ω)) qc (mstSel G K ids ω) (timesU G.cap K ω) P)

variable {lst} in
/-- **Theorem 9.9 for the step with the paper's cells**: the common guarantee `p/1000`, exactly as
for `algOuterSel` (the guarantee holds for every grid of mesh `1/(1024K+1)`, chosen per
configuration). -/
theorem algOuterPaper_guarantee (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) [Nonempty V] (hK : 1 ≤ K)
    (hKn : 1000 ≤ K) (hlam : 0 < G.minCut) (hpos : ∀ a, 0 < G.cap a) (ids : List E)
    (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * Real.exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) :
    HasCommonGuarantee G (algOuterPaper σ lst hK hpos qc ids P) (p / 1000) := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  have hnum : p / 1000 ≤ 998 / 1000 * (p / 200 - 2 * (p / 10000)) := by nlinarith
  have hK0 : 0 < K := by omega
  have hτ : ∀ ω, ∀ f ∈ mstSel G K ids ω, 0 < timesU G.cap K ω f :=
    fun ω f _ => timesU_pos hK hpos ω f
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun C hC => ?_⟩
  · have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut univ ω) B)
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam univ B hBl).trans (ite_conv _ _ _ _)))
    have hg' := disjoint_introU_mono G.cap K G.minCut (mstSel G K ids ω) B ω hg
    exact alg_49SO σ hlst hK hKn (paper_grid_ok hK (paperA_pos hK hpos ids ω)) hlam P hp hp1 hR
      hbudget hq (hτ ω) hB (fun e he heB => Finset.disjoint_left.1 hg' he heB)
  · have hB' : G.capOf B ≤ 74 / 100 * G.minCut := by
      rw [show (74 : ℝ) / 100 = 37 / 50 by norm_num]; exact hB
    have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut univ ω) B)
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam univ B hBl).trans (ite_conv _ _ _ _)))
    have hg' := disjoint_introU_mono G.cap K G.minCut (mstSel G K ids ω) B ω hg
    exact alg_74SO σ hlst hK hKn (paper_grid_ok hK (paperA_pos hK hpos ids ω)) hlam P hp hp1 hR
      hbudget hq (hτ ω) hB' (fun e he heB => Finset.disjoint_left.1 hg' he heB)
  · have hBC : ∑ b ∈ univ.filter (G.Crosses C), G.cap b ≤ G.minCut := le_of_eq hC.2
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut univ ω) (univ.filter (G.Crosses C)))
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam univ _ hBC).trans (ite_conv _ _ _ _)))
    have hg' := disjoint_introU_mono G.cap K G.minCut (mstSel G K ids ω) _ ω hg
    exact alg_cutSO σ hlst hK hKn (paper_grid_ok hK (paperA_pos hK hpos ids ω)) hlam P hp hp1 hR
      hbudget hq (hτ ω) hC (fun e he hcr => Finset.disjoint_left.1 hg' he (by simp [hcr]))

variable {lst} in
/-- **The paper step's law is the §8.2 generation pushed through the selection**: for every set of
trees, its probability is the average over the priorities `ω` (law `nuU`) of the expectation, over
the §8.2 counts on the paper's cells (independent Poisson, means `paperMean` with scale
`A_a = L/τ_e`: per-edge totals `Pois(L c_a/τ_e)` split by the cell probabilities), of the
selection's kernel. -/
theorem algOuterPaper_apply (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hK : 1 ≤ K)
    (hpos : ∀ a, 0 < G.cap a) (qc : ℝ) {ids : List E} (hids : ∀ e, e ∈ ids)
    (P : ForestKernel G p) (S : Set (Finset E)) :
    (algOuterPaper σ lst hK hpos qc ids P).μ S =
      letI : MeasurableSpace E := ⊤
      haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
      Ex (nuU G.cap hpos) fun ω => ∫⁻ n, kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst
          G K qc (fun b => gridSet (paperA G K ids ω b) (1024 * K)) (mstSel G K ids ω)
          (timesU G.cap K ω) (embP (paperA G K ids ω) (1024 * K) n)) S
        ∂(TZero.lowLaw (paperMean G.cap (paperA G K ids ω) (1024 * K))) := by
  unfold algOuterPaper
  rw [pmfMix_apply]
  congr 1
  funext ω
  exact algLawSO_eq_paper σ hlst hK _ (paperA_pos hK hpos ids ω) qc _ _ (paperA_ok hids ω) P S

variable {lst} in
/-- **The formal tower's step reads only the cells before the deadlines.** For the step
`algOuterSel` with any grids (in particular `algStepMST`'s `gridSet 1 (1024K)`), the initial tree
`mstSel`, and deadlines `paperA = L/τ_e`, the law is unchanged when the counts of every edge are cut
at its deadline. -/
theorem algOuterSel_mst_apply_cut (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hK : 1 ≤ K)
    {Γ : E → Set ℝ} (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hpos : ∀ a, 0 < G.cap a) (qc : ℝ) {ids : List E} (hids : ∀ e, e ∈ ids)
    (P : ForestKernel G p) (S : Set (Finset E)) :
    (algOuterSel σ lst hK hΓ hpos qc (mstSel G K ids) P).μ S =
      letI : MeasurableSpace E := ⊤
      haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
      Ex (nuU G.cap hpos) fun ω => ∫⁻ c, kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst
          G K qc Γ (mstSel G K ids ω) (timesU G.cap K ω) (cutF (paperA G K ids ω) c)) S
        ∂(cellLaw Γ G.cap) := by
  unfold algOuterSel
  rw [pmfMix_apply]
  congr 1
  funext ω
  exact algLawSO_eq_cut σ hlst hK hΓ _ qc _ _ (paperA_ok hids ω) P S

end PaperStep

/-! ### The tower levels -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (σ : E ≃ E)
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) {ids : List E}
  (hids : ∀ e, e ∈ ids)

include hlst hids in
/-- **The faithful tower's step (`algStepMST`) reads only the cells before the deadlines
`L/τ_e`**, on its own grid `gridSet 1 (1024K)`. -/
theorem algStepMST_apply_cut (s r : ℕ) (v : ℕ → ℕ) (prev : Family E (targetProb r))
    {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H)
    (S : Set (Finset E)) :
    (algStepMST σ ids lst s r v prev H hH).μ S =
      letI : MeasurableSpace E := ⊤
      haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
      Ex (nuU H.cap hH.2.1) fun ω => ∫⁻ c, kerL (Kof towerC s r v) (kernelOf prev hH)
          (selListAllO (fun r => σ (slotEdge r)) lst lst H (Kof towerC s r v) (qcOf W s r v)
            (fun _ => gridSet 1 (1024 * Kof towerC s r v)) (mstSel H (Kof towerC s r v) ids ω)
            (timesU H.cap (Kof towerC s r v) ω)
            (cutF (paperA H (Kof towerC s r v) ids ω) c)) S
        ∂(cellLaw (fun _ => gridSet 1 (1024 * Kof towerC s r v)) H.cap) :=
  algOuterSel_mst_apply_cut σ hlst (one_le_Kof s r v) (fun _ => grid_ok _ (one_le_Kof s r v))
    hH.2.1 (qcOf W s r v) hids (kernelOf prev hH) S

/-- **The step at depth `r` with the paper's §8.2 cells** (grids `gridSet (L/τ_e) (1024K)`). -/
def algStepPaper (lst : Finset E → List E) (s r : ℕ) (v : ℕ → ℕ) (prev : Family E (targetProb r))
    {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H) : TreeLaw H :=
  algOuterPaper σ lst (one_le_Kof s r v) hH.2.1 (qcOf W s r v) ids (kernelOf prev hH)

include hlst in
lemma algStepPaper_guarantee (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r))
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H)
    (hlam : 0 < H.minCut) :
    HasCommonGuarantee H (algStepPaper σ (ids := ids) lst s r v prev H hH)
      (targetProb (r + 1)) := by
  have hb := step_budget.choose_spec.2 s r (v r) hrs (targetProb r) le_rfl
  have hg := algOuterPaper_guarantee σ hlst (one_le_Kof s r v) (Kof_ge s r v) hlam hH.2.1 ids
    (kernelOf prev hH) (targetProb_pos r).le (targetProb_le_one r) (one_le_Rof v hrs)
    (by unfold Kof Rof; exact hb) (qc := qcOf W s r v) le_rfl
  rw [targetProb_succ]
  exact hg

/-- One paper-cell recursive step on families. -/
def stepFamPaper (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨algStepPaper σ (ids := ids) lst s r v prev H hH,
      algStepPaper_guarantee σ hlst s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam), diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

/-- **The tower with the paper's §8.2 cells**: as `lawAtMST`, each level reading the per-edge
grids `gridSet (L/τ_e) (1024K)`. -/
def lawAtPaper (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFamLitAlg
  | r + 1, _ => stepFamPaper σ hlst (ids := ids) s r v (by omega) (lawAtPaper s v r (by omega))

end Tower

end

end ExactMinCut.Bridge82

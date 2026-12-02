import Mathlib
import ExactMinCut.Section08.RoundedLink

/-!
# The machine's rounded call selects the faithful step's forests, cell configuration by cell
configuration

Paper reference: §8.2 ("an ordinary occurrence stores a doubled priority register `A` … physical
time `L k/(2D A)`; an initial-tree edge uses the pair `(κ_f, 2D)`"), §8.3 (steps 2–4).

The machine's records (`RoundedPostRun`): the generated occurrences `evts 0 L` (edge `j`, cell
`(r, k)`, key register `2^r d_j`, machine time `k/(2^r d_j)`), then the initial-tree edges `tl t`
(key register `κ_t = kap t`, machine time `2D/κ_t`). The faithful step (`AggStep.algOuterAgg` with
the paper grids `gridSet (A a) D`) reads cell counts `c : Fin m × ℝ → ℕ` on the grid points
`gridPt (A a) D r k = A_a k/(2^r 2D)` and inserts the tree edges `Tr` at times `τ_f`.

* `cOf A D L`: the faithful counts read off the machine's cells (`c (a, p)` is the number of
  generated occurrences of `a` whose cell ends at `p`); `TrOf T tl`: the tree edges.
* `Inst`: the machine's denominators and tree registers are the faithful deadlines and tree times
  up to one common factor `κ₀`: `d_j = 2D/(κ₀ A_j)`, `κ_t = 2D/(κ₀ τ_{tl t})` (for the paper,
  `D = L = 1024K`, `A_a = L/κ_{f(a)}`, `τ_f = L/κ_f`, `κ₀ = 2` gives `d_j = κ_{f(j)}`, `κ_t = κ_f`).
* `corr_of_inst`: the records satisfy `RoundedLink.Corr` for `(Γ, Tr, τ, c) =
  (gridSet (A ·) D, TrOf T tl, τ, cOf A D L)`.
* `meetsP_full`: if the initial-tree edges span `G` and `1 ≤ qcap`, the full record list meets the
  bound (so the "no meeting" case never occurs).
* **`selF_eq_faithful`**: for every index `I`, the machine's output `selF G K qcap D T L tl d kap I`
  is the faithful step's pass forest `forest G I (selListAllO ordI lstS lstS G K qc Γ Tr τ c)`.
-/

namespace ExactMinCut.Section08.RoundedLink

open Classical Finset ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverPass ExactMinCut.Section09 ExactMinCut.Section09.AllCells
  ExactMinCut.Section10.LevelStopE4 ExactMinCut.StopMain ExactMinCut.OrderMain
  ExactMinCut.Section08.RoundedCall ExactMinCut.Section08.GenSampler

noncomputable section

variable {n m : ℕ} [NeZero m]

/-! ### Lists and index filters -/

lemma countP_range (P : ℕ → Prop) : ∀ N, (List.range N).countP (fun x => decide (P x)) =
    ((range N).filter P).card
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.countP_append, countP_range P N, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : P N
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]; simp [h]
    · rw [ite_eq_right h]; simp [h]

lemma map_getD_range {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun x => l.getD x d) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h2]

lemma card_filter_getD {α : Type} (l : List α) (d : α) (P : α → Prop) :
    ((range l.length).filter fun x => P (l.getD x d)).card =
      (l.filter fun e => decide (P e)).length := by
  rw [← List.countP_eq_length_filter, ← countP_range]
  conv_rhs => rw [← map_getD_range l d]
  rw [List.countP_map]
  rfl

/-! ### The faithful configuration of a machine run -/

/-- The faithful counts read from the machine's cells. -/
def cOf (A : Fin m → ℝ) (D : ℕ) (L : List (List (ℕ × ℕ))) : Fin m × ℝ → ℕ := fun x =>
  ((evts 0 L).filter fun e => decide (e.1 = (x.1 : ℕ) ∧ gridPt (A x.1) D (e.2.1 : ℤ) e.2.2 = x.2)).length

/-- The initial-tree edges of a machine run. -/
def TrOf (T : ℕ) (tl : ℕ → ℕ) : Finset (Fin m) := (range T).image fun t => fm m (tl t)

/-- The paper grids. -/
def ΓOf (A : Fin m → ℝ) (D : ℕ) : Fin m → Set ℝ := fun a => gridSet (A a) D

/-- **The machine's registers encode the faithful deadlines and tree times** (common factor `κ₀`). -/
structure Inst (A τ : Fin m → ℝ) (D T : ℕ) (L : List (List (ℕ × ℕ))) (tl : ℕ → ℕ) (d kap : ℕ → ℝ)
    (κ0 : ℝ) : Prop where
  cells : ∀ e ∈ evts 0 L, e.1 < m ∧ D < e.2.2 ∧ e.2.2 ≤ 2 * D
  hD : 0 < D
  hA : ∀ a, 0 < A a
  hd : ∀ j < m, d j = 2 * D / (κ0 * A (fm m j))
  htl : ∀ t < T, tl t < m
  hinj : ∀ t < T, ∀ t' < T, tl t = tl t' → t = t'
  hτ : ∀ t < T, 0 < τ (fm m (tl t))
  hkap : ∀ t < T, kap t = 2 * D / (κ0 * τ (fm m (tl t)))

lemma fm_inj {x y : ℕ} (hx : x < m) (hy : y < m) (h : fm m x = fm m y) : x = y := by
  have := congrArg Fin.val h
  rwa [fm_val' hx, fm_val' hy] at this

variable {A τ : Fin m → ℝ} {D T : ℕ} {L : List (List (ℕ × ℕ))} {tl : ℕ → ℕ} {d kap : ℕ → ℝ}
  {κ0 : ℝ}

/-- The machine time of an occurrence is `κ₀ ×` its cell's grid point. -/
lemma q_occ (hκ : 0 < κ0) (hI : Inst A τ D T L tl d kap κ0) {x : ℕ} (hx : x < (evts 0 L).length) :
    qOf (kkOf (evts 0 L) D) (AOf (evts 0 L) d kap) x =
      κ0 * gridPt (A (fm m ((evts 0 L).getD x (0, 0, 0)).1)) D
        ((((evts 0 L).getD x (0, 0, 0)).2.1 : ℕ) : ℤ) ((evts 0 L).getD x (0, 0, 0)).2.2 := by
  set e := (evts 0 L).getD x (0, 0, 0) with he
  have hmem : e ∈ evts 0 L := by
    rw [he, List.getD_eq_getElem _ _ hx]; exact List.getElem_mem _
  have hj := (hI.cells e hmem).1
  have hA := hI.hA (fm m e.1)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hI.hD
  unfold qOf kkOf AOf gridPt
  rw [ite_eq_left hx, ite_eq_left hx, ← he, hI.hd _ hj, zpow_natCast]
  field_simp

lemma q_tree (hκ : 0 < κ0) (hI : Inst A τ D T L tl d kap κ0) {x : ℕ}
    (hx : ¬ x < (evts 0 L).length) (hxT : x - (evts 0 L).length < T) :
    qOf (kkOf (evts 0 L) D) (AOf (evts 0 L) d kap) x =
      κ0 * τ (fm m (tl (x - (evts 0 L).length))) := by
  have hτ := hI.hτ _ hxT
  have hDr : (0 : ℝ) < D := by exact_mod_cast hI.hD
  unfold qOf kkOf AOf
  rw [ite_eq_right hx, ite_eq_right hx, hI.hkap _ hxT]
  push_cast
  field_simp

/-- **The machine's records are the faithful configuration's events.** -/
theorem corr_of_inst (hκ : 0 < κ0) (hI : Inst A τ D T L tl d kap κ0) :
    Corr (evR m L tl) (qOf (kkOf (evts 0 L) D) (AOf (evts 0 L) d kap)) ((evts 0 L).length + T)
      (ΓOf A D) (TrOf T tl) τ (cOf A D L) κ0 where
  tree x hx f hf := by
    have hxl : ¬ x < (evts 0 L).length := by
      intro h; simp [evR, evOf, h] at hf
    simp only [evR, evOf, hxl, ↓reduceIte, Event.tree.injEq] at hf
    have hxT : x - (evts 0 L).length < T := by omega
    refine ⟨?_, ?_⟩
    · rw [← hf]; exact mem_image.2 ⟨_, mem_range.2 hxT, rfl⟩
    · rw [q_tree hκ hI hxl hxT, hf]
  treeU f hf := by
    obtain ⟨t0, ht0, rfl⟩ := mem_image.1 hf
    have ht0' := mem_range.1 ht0
    rw [card_eq_one]
    refine ⟨(evts 0 L).length + t0, ?_⟩
    ext x
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hx, hev⟩
      have hxl : ¬ x < (evts 0 L).length := by
        intro h; simp [evR, evOf, h] at hev
      simp only [evR, evOf, hxl, ↓reduceIte, Event.tree.injEq] at hev
      have hxT : x - (evts 0 L).length < T := by omega
      have := hI.hinj _ hxT _ ht0' (fm_inj (hI.htl _ hxT) (hI.htl _ ht0') hev)
      omega
    · rintro rfl
      refine ⟨by omega, ?_⟩
      simp [evR, evOf]
  occ a p := by
    set evl := evts 0 L with hevl
    have hfilt : ((range (evl.length + T)).filter fun x => evR m L tl x = .occ a ∧
        qOf (kkOf evl D) (AOf evl d kap) x = κ0 * p) =
        (range evl.length).filter fun x => (evl.getD x (0, 0, 0)).1 = (a : ℕ) ∧
          gridPt (A a) D (((evl.getD x (0, 0, 0)).2.1 : ℕ) : ℤ) (evl.getD x (0, 0, 0)).2.2 = p := by
      ext x
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hx, hev, hq⟩
        have hxl : x < evl.length := by
          by_contra h; simp [evR, evOf, ← hevl, h] at hev
        have hmem : evl.getD x (0, 0, 0) ∈ evl := by
          rw [List.getD_eq_getElem _ _ hxl]; exact List.getElem_mem _
        have hj := (hI.cells _ hmem).1
        simp only [evR, evOf, ← hevl, hxl, ↓reduceIte, Event.occ.injEq] at hev
        have hja : (evl.getD x (0, 0, 0)).1 = (a : ℕ) := by
          rw [← hev, fm_val' hj]
        refine ⟨hxl, hja, ?_⟩
        rw [q_occ hκ hI hxl, hev] at hq
        exact mul_left_cancel₀ hκ.ne' hq
      · rintro ⟨hxl, hja, hgp⟩
        have hev : evR m L tl x = .occ a := by
          simp only [evR, evOf, ← hevl, hxl, ↓reduceIte, hja, fm_val]
        refine ⟨by omega, hev, ?_⟩
        rw [q_occ hκ hI hxl]
        have : fm m (evl.getD x (0, 0, 0)).1 = a := by rw [hja, fm_val]
        rw [this, hgp]
    rw [hfilt]
    refine (Eq.trans ?_ (card_filter_getD evl (0, 0, 0) (fun e => e.1 = (a : ℕ) ∧
      gridPt (A a) D ((e.2.1 : ℕ) : ℤ) e.2.2 = p))).trans ?_
    · congr 1; ext x; simp only [mem_filter]
    unfold cv
    split_ifs with hp
    · unfold cOf; rw [← hevl]; congr 2; funext e; exact decide_eq_decide.2 Iff.rfl
    · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he hP
      simp only [decide_eq_true_eq] at hP
      apply hp
      have hc := hI.cells e he
      exact ⟨(e.2.1 : ℤ), e.2.2, by omega, hc.2.2, hP.2.symm⟩

/-! ### The bound is met by the full list -/

section Full

variable (G : Multigraph (Fin n) (Fin m)) (K : ℕ)

lemma tree_sub_runEvents :
    ∀ (l : List (Event (Fin m))) (st : PState (Fin m)), st.tree ⊆ (runEvents G K st l).tree ∧
      ∀ f, Event.tree f ∈ l → f ∈ (runEvents G K st l).tree
  | [], st => ⟨subset_rfl, fun f h => by simp at h⟩
  | e :: l, st => by
    have hstep : st.tree ⊆ (step G K st e).tree ∧ ∀ f, e = .tree f → f ∈ (step G K st e).tree := by
      cases e with
      | tree g =>
        refine ⟨fun x hx => ?_, fun f hf => ?_⟩
        · simp [step, hx]
        · cases hf; simp [step]
      | occ g =>
        refine ⟨fun x hx => ?_, fun f hf => by cases hf⟩
        simp only [step]
        split_ifs <;> simpa using hx
    have ih := tree_sub_runEvents l (step G K st e)
    have hr : runEvents G K st (e :: l) = runEvents G K (step G K st e) l := rfl
    rw [hr]
    refine ⟨hstep.1.trans ih.1, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with h | h
    · exact ih.1 (hstep.2 f h.symm)
    · exact ih.2 f h

lemma compCount_le_one_of_joined [Nonempty (Fin n)] {F : Finset (Fin m)}
    (h : ∀ u v, G.Joined F u v) : compCount G F ≤ 1 := by
  unfold compCount comps
  have : univ.image (comp G F) ⊆ {univ} := by
    intro C hC
    obtain ⟨v, -, rfl⟩ := mem_image.1 hC
    rw [mem_singleton]; ext x; simp [comp, h v x]
  exact (card_le_card this).trans (by simp)

/-- **The full record list meets the bound** when the initial-tree edges span `G`. -/
theorem meetsP_full [Nonempty (Fin n)] (hK : 1 ≤ K) {qcap : ℕ} (hq1 : 1 ≤ qcap)
    {Tr : Finset (Fin m)} (hspan : ∀ u v, G.Joined Tr u v) (l : List (Event (Fin m)))
    (hl : ∀ f ∈ Tr, Event.tree f ∈ l) : compCount G (forest G (K - 1) l) ≤ qcap := by
  refine le_trans (compCount_le_one_of_joined G fun u v => ?_) hq1
  rw [passes_prefix G K l (K - 1) (by omega)]
  unfold joinedAt
  refine Section08.joined_mono G (fun f hf => ?_) (hspan u v)
  exact mem_union_left _ ((tree_sub_runEvents G K l PState.empty).2 f (hl f hf))

end Full

/-! ### The machine's output is the faithful step's forest -/

section Output

variable (G : Multigraph (Fin n) (Fin m)) (K qcap : ℕ) (qc : ℝ)

/-- **The machine's forest is the faithful step's pass forest** (bound met by the empty state or by
the full list). -/
theorem selF_eq_faithful (hK : 1 ≤ K) (hq : ∀ k : ℕ, ((k : ℝ) - 1 < qc ↔ k ≤ qcap))
    (hκ : 0 < κ0) (hI : Inst A τ D T L tl d kap κ0)
    (hEnd : Meet G K qc PState.empty ∨ MeetsP G K qcap (evS (evR m L tl)
      (psL (evR m L tl) (qOf (kkOf (evts 0 L) D) (AOf (evts 0 L) d kap)) (cpOf (evts 0 L))
        ((evts 0 L).length + T))) ((evts 0 L).length + T)) (I : ℕ) :
    selF G K qcap D T L tl d kap I =
      forest G I (selListAllO ordI lstS lstS G K qc (ΓOf A D) (TrOf T tl) τ (cOf A D L)) :=
  forest_selP_eq G K qcap qc (evR m L tl) (qOf (kkOf (evts 0 L) D) (AOf (evts 0 L) d kap))
    (cpOf (evts 0 L)) ((evts 0 L).length + T) (ΓOf A D) (TrOf T tl) τ (cOf A D L) κ0 hκ
    (corr_of_inst hκ hI) hK hq hEnd I

/-- Every initial-tree edge is among the sorted records. -/
lemma tree_mem_pre {f : Fin m} (hf : f ∈ TrOf T tl) :
    Event.tree f ∈ Recover.pre (evS (evR m L tl)
      (psL (evR m L tl) (qOf (kkOf (evts 0 L) D) (AOf (evts 0 L) d kap)) (cpOf (evts 0 L))
        ((evts 0 L).length + T))) ((evts 0 L).length + T) := by
  obtain ⟨t0, ht0, rfl⟩ := mem_image.1 hf
  have ht0' := mem_range.1 ht0
  set N := (evts 0 L).length + T
  set x := (evts 0 L).length + t0
  have hx : x < N := by omega
  have hkey := keyL_inj (evR m L tl) (qOf (kkOf (evts 0 L) D) (AOf (evts 0 L) d kap))
    (cpOf (evts 0 L))
  refine List.mem_map.2 ⟨rank (keyL (evR m L tl) (qOf (kkOf (evts 0 L) D)
    (AOf (evts 0 L) d kap)) (cpOf (evts 0 L))) N x, List.mem_range.2 (rank_lt hx), ?_⟩
  simp only [evS]
  have hp : psL (evR m L tl) (qOf (kkOf (evts 0 L) D) (AOf (evts 0 L) d kap)) (cpOf (evts 0 L)) N
      (rank (keyL (evR m L tl) (qOf (kkOf (evts 0 L) D) (AOf (evts 0 L) d kap))
        (cpOf (evts 0 L))) N x) = x := pos_rank hkey hx
  rw [hp]
  simp [evR, evOf, x]

/-- **The machine's forest is the faithful step's pass forest** when the initial-tree edges span
`G` and `1 ≤ qcap`. -/
theorem selF_eq_faithful_span [Nonempty (Fin n)] (hK : 1 ≤ K)
    (hq : ∀ k : ℕ, ((k : ℝ) - 1 < qc ↔ k ≤ qcap)) (hq1 : 1 ≤ qcap)
    (hκ : 0 < κ0) (hI : Inst A τ D T L tl d kap κ0) (hspan : ∀ u v, G.Joined (TrOf T tl) u v)
    (I : ℕ) :
    selF G K qcap D T L tl d kap I =
      forest G I (selListAllO ordI lstS lstS G K qc (ΓOf A D) (TrOf T tl) τ (cOf A D L)) :=
  selF_eq_faithful G K qcap qc hK hq hκ hI
    (Or.inr (meetsP_full G K hK hq1 hspan _ fun _ hf => tree_mem_pre hf)) I

end Output

end

end ExactMinCut.Section08.RoundedLink

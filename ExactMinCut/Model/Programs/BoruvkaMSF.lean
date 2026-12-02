import Mathlib
import ExactMinCut.Model.Programs.KKTFull
import ExactMinCut.Model.Programs.MatulaFull

/-!
# A verified maximum spanning forest by iterated Borůvka steps

Paper reference: the maximum spanning forest of Karger, Klein and Tarjan used in §7–§8 (mathematics
in `Graph/KKT.lean`, `Graph/Boruvka.lean`); this file gives the deterministic `O((m + n) log n)`
Borůvka iteration on the machine, a step toward KKT.

**The program** (`msfB`). The current graph is a quotient `G.quotient π` of the input multigraph
`G` on `Fin n` with edges `Fin m`, stored as an edge array at `A` (edges keep their identities, so
the weights stay at real addresses `0, …, m − 1`). The flags `OUT[k]` (word memory `Z + k`,
`Z ≥ 2^{w₀}`) record the edges chosen so far. While the flag `go` (register `30`) is set:
1. `boruvkaStep` (verified in `BoruvkaStep.lean`) runs on the current graph at word size `w₀`;
2. a pass over the edges reads the selection from the auxiliary array `H` left at addresses
   `0, …, 4m − 1` (edge `k` is selected iff `mem (4k) ≠ mem (4k + 1)`), sets `OUT[k] := 1` for the
   selected edges, and sets `go` iff some edge was selected;
3. the contracted edge array at `Co` is copied back to `A`, and the vertex count is updated.

**Main results.**
* `sel_sub_T`: if the chosen edges `F` lie in the maximum spanning tree `T` and `π` has the fibres
  of `F`, every edge selected on `G.quotient π` lies in `T` (with distinct weights).
* `T_eq_of_loops`: once every edge of `G.quotient π` is a loop, `T = F`.
* `halve`: a Borůvka step at least halves the number of non-isolated vertices (`nonIso`), so the
  loop runs at most `⌊log₂ n⌋ + 2` times (`μ`, `mu_lt`).
* `msfB_triple`: the program halts with `OUT[k] = 1` iff edge `k` is in the maximum spanning tree
  `T` (and `0` otherwise), at cost `≤ (⌊log₂ n⌋ + 2) · (366 n + 1200 m + 202) + 24 m + 20`, i.e.
  `O((m + n) log n)`. Hypotheses: distinct weights, `T` a maximum spanning tree (so `G` spans).

**Frames.** `boruvkaStep` runs at word size `w₀` (`exec_widen` lifts the run to `w ≥ w₀`); all its
stores stay below `2^{w₀}` (`below_frame`), so the flags at `Z ≥ 2^{w₀}` survive; it writes no real
memory (`rmem_frame`) and no register `20–25` or `≥ 30` (`regs_frame`).
-/

namespace ExactMinCut.Model.Programs.BoruvkaMSF

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.Boruvka

set_option linter.unusedSimpArgs false

noncomputable section

/-! ### Mathematics -/

section Math

variable {n m : ℕ}

/-- A non-loop edge crosses `{x}` iff exactly one of its ends is `x`. -/
lemma crosses_single {c : ℕ} (Q : Multigraph (Fin c) (Fin m)) (x : Fin c) (f : Fin m) :
    Q.Crosses {x} f ↔ ((Q.ends f).1 = x ∧ (Q.ends f).2 ≠ x) ∨
      ((Q.ends f).2 = x ∧ (Q.ends f).1 ≠ x) := by
  unfold Multigraph.Crosses
  simp only [mem_singleton]
  by_cases h1 : (Q.ends f).1 = x <;> by_cases h2 : (Q.ends f).2 = x <;> simp [h1, h2]

/-- Vertex `y` is not isolated: some edge crosses `{y}`. -/
def NI {c : ℕ} (Q : Multigraph (Fin c) (Fin m)) (y : Fin c) : Prop := ∃ f : Fin m, Q.Crosses {y} f

instance {c : ℕ} (Q : Multigraph (Fin c) (Fin m)) : DecidablePred (NI Q) := Classical.decPred _

/-- The number of non-isolated vertices. -/
def nonIso {c : ℕ} (Q : Multigraph (Fin c) (Fin m)) : ℕ := (univ.filter (NI Q)).card

lemma nonIso_le {c : ℕ} (Q : Multigraph (Fin c) (Fin m)) : nonIso Q ≤ c := by
  unfold nonIso
  exact (card_filter_le _ _).trans (by simp)

variable {R : ℕ → ℝ}

/-- **Halving.** After contracting the selected edges, at most half the non-isolated vertices
remain. -/
theorem halve {c c' : ℕ} {Q : Multigraph (Fin c) (Fin m)} {π₂ : Fin c → Fin c'}
    (hπ : ∀ x y, π₂ x = π₂ y ↔ Q.Joined (sel Q R) x y) :
    2 * nonIso (Q.quotient π₂) ≤ nonIso Q := by
  classical
  unfold nonIso
  -- every non-isolated vertex of the quotient has two non-isolated preimages
  have key : ∀ y ∈ univ.filter (NI (Q.quotient π₂)),
      2 ≤ ((univ.filter (NI Q)).filter fun a => π₂ a = y).card := by
    intro y hy
    obtain ⟨f, hf⟩ := (mem_filter.1 hy).2
    rw [crosses_single] at hf
    -- an end of `f` mapping to `y`, and its other end
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : Fin c, ((Q.ends f = (a, b)) ∨ (Q.ends f = (b, a))) ∧
        π₂ a = y ∧ π₂ b ≠ y := by
      rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(Q.ends f).1, (Q.ends f).2, Or.inl rfl, h1, h2⟩
      · exact ⟨(Q.ends f).2, (Q.ends f).1, Or.inr rfl, h1, h2⟩
    have hneab : a ≠ b := fun h => hb (h ▸ ha)
    have hNa : NI Q a := by
      refine ⟨f, (crosses_single Q a f).2 ?_⟩
      rcases hab with h | h <;> rw [h]
      · exact Or.inl ⟨rfl, fun e => hneab e.symm⟩
      · exact Or.inr ⟨rfl, fun e => hneab e.symm⟩
    obtain ⟨s, hs, hsc⟩ := sel_covers (G := Q) (R := R) a hNa
    rw [crosses_single] at hsc
    obtain ⟨b', hb'a, hjoin, hcb'⟩ : ∃ b' : Fin c, b' ≠ a ∧ Q.Joined (sel Q R) a b' ∧
        Q.Crosses {b'} s := by
      rcases hsc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(Q.ends s).2, h2, ?_, (crosses_single Q _ s).2
          (Or.inr ⟨rfl, by rw [h1]; exact h2.symm⟩)⟩
        rw [← h1]; exact Section08.joined_of_mem Q hs
      · refine ⟨(Q.ends s).1, h2, ?_, (crosses_single Q _ s).2
          (Or.inl ⟨rfl, by rw [h1]; exact h2.symm⟩)⟩
        rw [← h1]; exact Section08.joined_symm Q (Section08.joined_of_mem Q hs)
    have hπb' : π₂ b' = y := by rw [← ha]; exact ((hπ a b').2 hjoin).symm
    refine Finset.one_lt_card.2 ⟨a, ?_, b', ?_, fun e => hb'a e.symm⟩
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hNa⟩, ha⟩
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨s, hcb'⟩⟩, hπb'⟩
  set N := univ.filter (NI Q)
  set N' := univ.filter (NI (Q.quotient π₂))
  have hfib : (N.filter fun a => π₂ a ∈ N').card =
      ∑ y ∈ N', ((N.filter fun a => π₂ a ∈ N').filter fun a => π₂ a = y).card :=
    card_eq_sum_card_fiberwise (fun a ha => (mem_filter.1 ha).2)
  have hsum : ∑ y ∈ N', ((N.filter fun a => π₂ a ∈ N').filter fun a => π₂ a = y).card =
      ∑ y ∈ N', (N.filter fun a => π₂ a = y).card := by
    refine sum_congr rfl fun y hy => ?_
    rw [filter_filter]
    congr 1
    ext a
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h3 ▸ hy, h3⟩
  have hle : 2 * N'.card ≤ ∑ y ∈ N', (N.filter fun a => π₂ a = y).card := by
    rw [mul_comm, card_eq_sum_ones, sum_mul]
    exact sum_le_sum fun y hy => by simpa using key y hy
  have hsub : (N.filter fun a => π₂ a ∈ N').card ≤ N.card := card_filter_le _ _
  omega

/-- Some edge is selected iff some vertex is not isolated. -/
lemma nonIso_pos {c : ℕ} {Q : Multigraph (Fin c) (Fin m)} {s : Fin m} (hs : s ∈ sel Q R) :
    0 < nonIso Q := by
  obtain ⟨x, hx, -⟩ := sel_best hs
  exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, ⟨s, hx⟩⟩⟩

/-- Without selected edges every edge is a loop. -/
lemma loops_of_sel {c : ℕ} {Q : Multigraph (Fin c) (Fin m)} (h : ∀ s : Fin m, s ∉ sel Q R)
    (f : Fin m) : (Q.ends f).1 = (Q.ends f).2 := by
  by_contra hne
  obtain ⟨s, hs, -⟩ := sel_covers (G := Q) (R := R) (Q.ends f).1
    ⟨f, (crosses_single Q _ f).2 (Or.inl ⟨rfl, fun e => hne e.symm⟩)⟩
  exact h s hs

/-- Without selected edges no vertex is non-isolated. -/
lemma nonIso_zero {c : ℕ} {Q : Multigraph (Fin c) (Fin m)} (h : ∀ s : Fin m, s ∉ sel Q R) :
    nonIso Q = 0 := by
  unfold nonIso
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro x - ⟨f, hf⟩
  rw [crosses_single] at hf
  have := loops_of_sel h f
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (this ▸ h1)
  · exact h2 (this.symm ▸ h1)

variable {G : Multigraph (Fin n) (Fin m)}

/-- **Selected edges are tree edges.** -/
theorem sel_sub_T {T F : Finset (Fin m)} {c : ℕ} {π : Fin n → Fin c}
    (hT : G.IsMaxSTOn univ (W R) T)
    (hw : Set.InjOn (W R) ((univ : Finset (Fin m)) : Set (Fin m)))
    (hFT : F ⊆ T) (hπ : ∀ u v, π u = π v ↔ G.Joined F u v) :
    sel (G.quotient π) R ⊆ T := by
  intro s hs
  obtain ⟨x, hx, hmax⟩ := sel_best (G := G.quotient π) (R := R) hs
  rw [crosses_single] at hx
  have he : (G.quotient π).ends s = (π (G.ends s).1, π (G.ends s).2) := rfl
  rw [he] at hx
  have hsF : s ∉ F := by
    intro hsF
    have heq : π (G.ends s).1 = π (G.ends s).2 := (hπ _ _).2 (Section08.joined_of_mem G hsF)
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (heq ▸ h1)
    · exact h2 (heq.symm ▸ h1)
  rw [mem_maxST_iff_quotient hT hw hFT hπ (mem_univ s) hsF]
  intro hj
  have bad : ∀ a b : Fin c, (G.quotient π).Joined (univ.filter fun g => W R s < W R g) a b →
      a = x → b ≠ x → False := by
    intro a b hab ha hb
    obtain ⟨e, he, hc⟩ := Frames.exists_crosses_of_joined hab (by rw [ha]; exact mem_singleton_self x)
      (by simpa using hb)
    have h1 := hmax e hc
    have h2 := (mem_filter.1 he).2
    linarith
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact bad _ _ hj h1 h2
  · exact bad _ _ (Section08.joined_symm _ hj) h1 h2

/-- **Termination.** Once every edge is a loop of `G.quotient π`, the chosen edges are the tree. -/
theorem T_eq_of_loops {T F : Finset (Fin m)} {c : ℕ} {π : Fin n → Fin c}
    (hT : G.IsMaxSTOn univ (W R) T)
    (hw : Set.InjOn (W R) ((univ : Finset (Fin m)) : Set (Fin m)))
    (hFT : F ⊆ T) (hπ : ∀ u v, π u = π v ↔ G.Joined F u v)
    (hl : ∀ f : Fin m, π (G.ends f).1 = π (G.ends f).2) : T = F := by
  refine Subset.antisymm (fun f hf => ?_) hFT
  by_contra hfF
  rw [mem_maxST_iff_quotient hT hw hFT hπ (mem_univ f) hfF] at hf
  apply hf
  rw [hl f]
  exact Section08.joined_refl _ _ _

/-- The fibres of the identity are connectivity by no edges. -/
lemma joined_empty_iff (x y : Fin n) : x = y ↔ G.Joined (∅ : Finset (Fin m)) x y := by
  constructor
  · rintro rfl; exact Section08.joined_refl _ _ _
  · intro h
    induction h with
    | refl => rfl
    | tail _ hab ih => obtain ⟨e, he, -⟩ := hab; exact absurd he (Finset.notMem_empty e)

/-- The fibres of a composed labelling. -/
lemma comp_fibres {F : Finset (Fin m)} {c c' : ℕ} {π : Fin n → Fin c} {π₂ : Fin c → Fin c'}
    (hπ : ∀ u v, π u = π v ↔ G.Joined F u v)
    (hπ₂ : ∀ x y, π₂ x = π₂ y ↔ (G.quotient π).Joined (sel (G.quotient π) R) x y) (u v : Fin n) :
    π₂ (π u) = π₂ (π v) ↔ G.Joined (sel (G.quotient π) R ∪ F) u v := by
  rw [hπ₂, joined_quotient_iff (G := G) (B := F) hπ]

/-! #### The measure -/

/-- The loop measure: `1` with no non-isolated vertex, else `⌊log₂ k⌋ + 2`. -/
def mu (k : ℕ) : ℕ := if k = 0 then 1 else Nat.log 2 k + 2

lemma mu_pos (k : ℕ) : 0 < mu k := by unfold mu; split_ifs <;> omega

lemma mu_lt {k k' : ℕ} (hk : 0 < k) (h : 2 * k' ≤ k) : mu k' < mu k := by
  have hk0 : k ≠ 0 := by omega
  unfold mu
  simp only [hk0, ↓reduceIte]
  split_ifs with h0
  · omega
  · have h1 : Nat.log 2 (k' * 2) = Nat.log 2 k' + 1 := Nat.log_mul_base (by norm_num) h0
    have h2 : Nat.log 2 (k' * 2) ≤ Nat.log 2 k := Nat.log_mono_right (show k' * 2 ≤ k by omega)
    omega

lemma mu_le {k N : ℕ} (h : k ≤ N) : mu k ≤ Nat.log 2 N + 2 := by
  unfold mu
  split_ifs
  · omega
  · have := Nat.log_mono_right (b := 2) h; omega

end Math

/-! ### The Borůvka step, keeping its auxiliary array -/

section StepH

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Bb Co A : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ}

/-- `Final`, together with the auxiliary array `H` (which records the selection). -/
def FinalH (n m Bc Co : ℕ) (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (st : State) : Prop :=
  Final n m Bc Co G R st ∧ EdgesIn (H G R) st.mem

theorem tailH_T (hL : Lay w n m Bc Bb Co A) :
    Triple w p ω (Mid n m Bc Bb Co A G R) (.seq zeroJ cLoop)
      (fun o st => o = .normal ∧ FinalH n m Bc Co G R st) (m * 64 + 7) := by
  refine lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, hEd, hlt, hjn, hsur⟩ := hst
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw1 : 1 < 2 ^ w := by omega
  have hEn : ∀ k < m, EU G k < n ∧ EV G k < n := fun k hk => ⟨EU_lt hk, EV_lt hk⟩
  have hloop := for_triple (w := w) (p := p) (ω := ω)
    (J := I4 n m Bc Bb Co A (EU G) (EV G) (st.regs 5) st.mem) (r := 26) (rb := 21) (N := m)
    (body := cBody) (b := 60) hw1 (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩)
    (fun j hj => cBody_T hL hEn (hM_of hEd) j hj)
  refine triple_cost_mono (triple_seq (CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval]))
    ?_) (triple_conseq hloop (fun x hx => hx) (fun o x ⟨ho, hI⟩ => ⟨ho, ?_, ?_⟩) le_rfl)) ?_
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, by simp, fun a _ => rfl,
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩ <;> simp [*]
  · obtain ⟨-, -, -, h5, hfr, hout⟩ := hI
    refine ⟨st.regs 5, fun x => ⟨st.mem (Bc + x), hlt x⟩, h5, fun x => ?_, fun l => ?_,
      fun x y => ?_, fun j => ?_⟩
    · exact hfr _ (Or.inr ⟨by omega, by have := x.2; omega⟩)
    · obtain ⟨x, hx⟩ := hsur l l.2
      exact ⟨x, Fin.ext hx⟩
    · rw [← joinedH_iff, ← hjn x y, Fin.ext_iff]
    · obtain ⟨o1, o2⟩ := hout j j.2
      refine ⟨?_, ?_⟩
      · rw [o1]; simp [Multigraph.quotient, EU_fin]
      · rw [o2]; simp [Multigraph.quotient, EV_fin]
  · obtain ⟨-, -, -, -, hfr, -⟩ := hI
    intro e
    have he := e.2
    rw [hfr _ (Or.inl (by omega)), hfr _ (Or.inl (by omega))]
    exact hEd e
  · simp [Expr.size]; omega

/-- **The Borůvka step, keeping `H`.** -/
theorem boruvkaStepH_triple (hL : Lay w n m Bc Bb Co A) :
    Triple w p ω (fun st => Base n m Bc Bb Co A st ∧
        (∀ j : Fin m, st.mem (A + 2 * j) = (G.ends j).1 ∧ st.mem (A + 2 * j + 1) = (G.ends j).2) ∧
        ∀ j : Fin m, st.rmem j = R j)
      boruvkaStep (fun o st => o = .normal ∧ FinalH n m Bc Co G R st)
      (366 * n + 1092 * m + 103) := by
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw1 : 1 < 2 ^ w := by omega
  have hEn : ∀ k < m, EU G k < n ∧ EV G k < n := fun k hk => ⟨EU_lt hk, EV_lt hk⟩
  have z : ∀ (P Q : State → Prop), (∀ st, P st → Q { st with regs := Function.update st.regs 26 0 })
      → Triple w p ω P zeroJ (fun o st => o = .normal ∧ Q st) 2 := fun P Q h =>
    lift fun st hst => CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval])) ⟨rfl, h st hst⟩
  have upd20 : ∀ (st : State) r, 20 ≤ r → r ≤ 25 →
      Function.update st.regs 26 0 r = st.regs r := fun st r h1 h2 =>
    Function.update_of_ne (by omega) _ _
  have baseZ : ∀ st : State, Base n m Bc Bb Co A st →
      Base n m Bc Bb Co A { st with regs := Function.update st.regs 26 0 } := by
    rintro st ⟨h20, h21, h22, h23, h24, h25⟩
    exact ⟨(upd20 st 20 le_rfl (by norm_num)).trans h20,
      (upd20 st 21 (by norm_num) (by norm_num)).trans h21,
      (upd20 st 22 (by norm_num) (by norm_num)).trans h22,
      (upd20 st 23 (by norm_num) (by norm_num)).trans h23,
      (upd20 st 24 (by norm_num) (by norm_num)).trans h24, (upd20 st 25 (by norm_num) le_rfl).trans h25⟩
  have t1 := z (fun st => Base n m Bc Bb Co A st ∧
        (∀ j : Fin m, st.mem (A + 2 * j) = (G.ends j).1 ∧ st.mem (A + 2 * j + 1) = (G.ends j).2) ∧
        ∀ j : Fin m, st.rmem j = R j) (I0 n m Bc Bb Co A (EU G) (EV G) R 0) (fun st ⟨hb, hin, hwt⟩ =>
    ⟨baseZ st hb, by simp, by omega,
      fun k hk => by
        obtain ⟨a, b⟩ := hin ⟨k, hk⟩
        exact ⟨by rw [a]; simp [EU, hk], by rw [b]; simp [EV, hk]⟩,
      fun k hk => hwt ⟨k, hk⟩, fun x hx => absurd hx (Nat.not_lt_zero _)⟩)
  have t2 := for_triple (w := w) (p := p) (ω := ω) (J := I0 n m Bc Bb Co A (EU G) (EV G) R)
    (r := 26) (rb := 20) (N := n) (body := initBody) (b := 10) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.1⟩) (fun j hj => initBody_T hL j hj)
  have t3 := z (I0 n m Bc Bb Co A (EU G) (EV G) R n) (I1 n m Bc Bb Co A (EU G) (EV G) R 0)
    (fun st ⟨hb, _, _, hin, hwt, hz⟩ => ⟨baseZ st hb, by simp, by omega, hin, hwt,
      fun x hx => by simpa [bestP] using hz x hx⟩)
  have t4 := for_triple (w := w) (p := p) (ω := ω) (J := I1 n m Bc Bb Co A (EU G) (EV G) R)
    (r := 26) (rb := 21) (N := m) (body := selBody) (b := 120) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩) (fun j hj => selBody_T hL hEn j hj)
  have t5 := z (I1 n m Bc Bb Co A (EU G) (EV G) R m) (I2 n m Bc Bb Co A (EU G) (EV G) R 0)
    (fun st ⟨hb, _, _, hin, _, hbest⟩ => ⟨baseZ st hb, by simp, by omega, hin, hbest,
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩)
  have t6 := for_triple (w := w) (p := p) (ω := ω) (J := I2 n m Bc Bb Co A (EU G) (EV G) R)
    (r := 26) (rb := 21) (N := m) (body := hBody) (b := 120) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩) (fun j hj => hBody_T hL hEn j hj)
  have t7 := callCC_T (p := p) (ω := ω) (G := G) (R := R) hL
  have t8 := tailH_T (p := p) (ω := ω) (G := G) (R := R) hL
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4 (triple_seq t5
    (triple_seq t6 (triple_seq t7 t8))))))
  exact triple_cost_mono hall (by ring_nf; omega)

/-- The selection, read from the auxiliary array. -/
lemma sel_iff_H {mem : ℕ → ℕ} (hE : EdgesIn (H G R) mem) (k : Fin m) :
    mem (4 * k) = mem (4 * k + 1) ↔ k ∉ sel G R := by
  have e1 := hE ⟨2 * k, by omega⟩
  have d1 : (2 * (k : ℕ)) / 2 = k := by omega
  simp only [H, d1, Nat.mul_mod_right, ↓reduceIte, Fin.eta] at e1
  rw [show 4 * (k : ℕ) = 2 * (2 * k) by ring, show 2 * (2 * (k : ℕ)) + 1 = 2 * (2 * k) + 1 from rfl,
    e1.1, e1.2]
  have hmem : k ∈ sel G R ↔ selP G R k := by simp [sel]
  rw [hmem]
  by_cases hs : selP G R k
  · simp only [hs, ↓reduceIte, not_true_eq_false, iff_false]
    intro h
    apply hs.1
    rw [EU_fin, EV_fin]
    exact h
  · simp [hs]

end StepH

/-! ### Frames of the Borůvka step -/

section StepFrame

lemma boruvkaStep_below : Below (· = 9) boruvkaStep := by
  have h := KKTFull.componentsLin_below
  simp only [boruvkaStep, zeroJ, Boruvka.initLoop, Boruvka.initBody, incJ, selLoop, selBody, updS,
    hLoop, hBody, callCC, cLoop, cBody, Below, SafeA, eA, e4, eC] at h ⊢
  simp [h]

lemma boruvkaStep_not_writes (r : ℕ) (hr : (20 ≤ r ∧ r ≤ 25) ∨ 30 ≤ r) :
    ¬ boruvkaStep.Writes r := by
  have hc : ∀ r, 14 ≤ r → ¬ CCLin.componentsLin.Writes r := componentsLin_not_writes
  have := hc r (by omega)
  simp only [boruvkaStep, zeroJ, Boruvka.initLoop, Boruvka.initBody, incJ, selLoop, selBody, updS,
    hLoop, hBody, callCC, cLoop, cBody, Stmt.Writes] at this ⊢
  simp only [this, or_false, false_or]
  omega

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Bb Co A : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ}

/-- **The Borůvka step with frames.** Run at `w₀`, lifted to `w ≥ w₀`. -/
theorem stepF (hle : w₀ ≤ w) (hL : Lay w₀ n m Bc Bb Co A) (S : State) :
    Triple w p ω (fun st => st = S ∧ Base n m Bc Bb Co A S ∧
        (∀ j : Fin m, S.mem (A + 2 * j) = (G.ends j).1 ∧ S.mem (A + 2 * j + 1) = (G.ends j).2) ∧
        (∀ j : Fin m, S.rmem j = R j) ∧ S.regs 9 < 2 ^ w₀)
      boruvkaStep (fun o st => o = .normal ∧ FinalH n m Bc Co G R st ∧
        (∀ x, 2 ^ w₀ ≤ x → st.mem x = S.mem x) ∧ st.rmem = S.rmem ∧
        ∀ r, (20 ≤ r ∧ r ≤ 25) ∨ 30 ≤ r → st.regs r = S.regs r)
      (366 * n + 1092 * m + 103) := by
  rintro st ⟨rfl, hB, hA, hR, h9⟩
  obtain ⟨N, o, st', c, he, ⟨ho, hF⟩, hc⟩ :=
    boruvkaStepH_triple (w := w₀) (p := p) (ω := ω) (G := G) (R := R) hL st ⟨hB, hA, hR⟩
  refine ⟨N, o, st', c, exec_widen hle N _ _ _ he, ⟨ho, hF, ?_, ?_, ?_⟩, hc⟩
  · exact (below_frame (· = 9) N _ _ _ _ _ he boruvkaStep_below (by rintro r rfl; exact h9)).2
  · exact rmem_frame N _ _ _ _ _ he Frames.boruvkaStep_no_rstore
  · intro r hr; exact regs_frame r N _ _ _ _ _ he (boruvkaStep_not_writes r hr)

end StepFrame

/-! ### The program -/

section Prog

/-- `mem (4 · j + off)` (`j` in register `31`). -/
def h4 (off : ℕ) : Expr := .load (.bin .add (.bin .mul (.const 4) (.reg 31)) (.const off))

/-- `j := j + 1`. -/
def inc31 : Stmt := .assign 31 (.bin .add (.reg 31) (.const 1))

/-- `OUT[j] := 1; go := 1`. -/
def flagSet : Stmt := .seq (.store (.bin .add (.reg 32) (.reg 31)) (.const 1)) (.assign 30 (.const 1))

/-- One edge of the flag pass: flag edge `j` if it was selected. -/
def flagBody : Stmt := .seq (.cond (.bin .eq (h4 0) (h4 1)) .nop flagSet) inc31

/-- The flag pass. -/
def flagPass : Stmt :=
  .seq (.assign 31 (.const 0)) (.seq (.assign 30 (.const 0))
    (.loop (.bin .lt (.reg 31) (.reg 21)) flagBody))

/-- `reg r + 2 j + off`. -/
def ad (r off : ℕ) : Expr :=
  .bin .add (.bin .add (.reg r) (.bin .mul (.const 2) (.reg 31))) (.const off)

/-- One edge of the copy pass `A ← Co`. -/
def copyBody : Stmt :=
  .seq (.store (ad 25 0) (.load (ad 24 0))) (.seq (.store (ad 25 1) (.load (ad 24 1))) inc31)

/-- The copy pass. -/
def copyPass : Stmt := .seq (.assign 31 (.const 0)) (.loop (.bin .lt (.reg 31) (.reg 21)) copyBody)

/-- One round. -/
def roundBody : Stmt :=
  .seq (.assign 9 (.const 0)) (.seq boruvkaStep (.seq flagPass (.seq copyPass (.assign 20 (.reg 5)))))

/-- Clearing one flag. -/
def zeroBody : Stmt := .seq (.store (.bin .add (.reg 32) (.reg 31)) (.const 0)) inc31

/-- **The maximum spanning forest program.** -/
def msfB : Stmt :=
  .seq (.assign 31 (.const 0)) (.seq (.loop (.bin .lt (.reg 31) (.reg 21)) zeroBody)
    (.seq (.assign 30 (.const 1)) (.loop (.reg 30) roundBody)))

end Prog

/-- The layout: the Borůvka layout at word size `w₀`, the flags at `Z ≥ 2^{w₀}`. -/
structure MLay (w₀ w n m Bc Bb Co A Z : ℕ) : Prop where
  lay : Lay w₀ n m Bc Bb Co A
  hle : w₀ ≤ w
  hZ : 2 ^ w₀ ≤ Z
  hW : Z + m + 2 < 2 ^ w

/-! ### Expression values -/

section Eval

variable {w : ℕ}

lemma reg_eval (st : State) (r : ℕ) : (Expr.reg r).eval w st = some (st.regs r) := rfl

lemma h4_eval (st : State) {j off : ℕ} (h31 : st.regs 31 = j) (hb : 4 * j + off + 4 < 2 ^ w) :
    (h4 off).eval w st = some (st.mem (4 * j + off)) := by
  have h1 : (4 : ℕ) < 2 ^ w := by omega
  have h2 : 4 * j < 2 ^ w := by omega
  have h3 : off < 2 ^ w := by omega
  have h5 : 4 * j + off < 2 ^ w := by omega
  simp [h4, Expr.eval, BinOp.eval, h31, h1, h2, h3, h5]

lemma ad_eval (st : State) {r B j off : ℕ} (hr : st.regs r = B) (h31 : st.regs 31 = j)
    (hb : B + 2 * j + off + 2 < 2 ^ w) :
    (ad r off).eval w st = some (B + 2 * j + off) := by
  have h1 : (2 : ℕ) < 2 ^ w := by omega
  have h2 : 2 * j < 2 ^ w := by omega
  have h3 : off < 2 ^ w := by omega
  have h5 : B + 2 * j < 2 ^ w := by omega
  have h6 : B + 2 * j + off < 2 ^ w := by omega
  simp [ad, Expr.eval, BinOp.eval, hr, h31, h1, h2, h3, h5, h6]

lemma zj_eval (st : State) {Z j : ℕ} (h32 : st.regs 32 = Z) (h31 : st.regs 31 = j)
    (hb : Z + j < 2 ^ w) :
    (Expr.bin .add (.reg 32) (.reg 31)).eval w st = some (Z + j) := by
  simp [Expr.eval, BinOp.eval, h32, h31, hb]

lemma inc_eval (st : State) {j : ℕ} (h31 : st.regs 31 = j) (hb : j + 1 < 2 ^ w) :
    (Expr.bin .add (.reg 31) (.const 1)).eval w st = some (j + 1) := by
  have : (1 : ℕ) < 2 ^ w := by omega
  simp [Expr.eval, BinOp.eval, h31, hb, this]

end Eval

/-- A memory write. -/
def wmem (st : State) (a v : ℕ) : State :=
  { st with mem := Function.update st.mem a v, touched := st.touch a }

lemma ex_succ (P : ℕ → Prop) (j : ℕ) : (∃ k < j + 1, P k) ↔ (∃ k < j, P k) ∨ P j := by
  constructor
  · rintro ⟨k, hk, hP⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · exact Or.inl ⟨k, h, hP⟩
    · exact Or.inr hP
  · rintro (⟨k, hk, hP⟩ | hP)
    · exact ⟨k, by omega, hP⟩
    · exact ⟨j, by omega, hP⟩

/-! ### The flag pass -/

section FlagPass

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Bb Co A Z : ℕ}

open Classical in
/-- The flag pass invariant (`X` is the state before the pass). -/
def FJ (m Z : ℕ) (X : State) (j : ℕ) (st : State) : Prop :=
  st.regs 21 = m ∧ st.regs 31 = j ∧ j ≤ m ∧ st.regs 32 = Z ∧
    (∀ r, r ≠ 30 → r ≠ 31 → st.regs r = X.regs r) ∧ st.rmem = X.rmem ∧
    (∀ a, (a < Z ∨ Z + m ≤ a) → st.mem a = X.mem a) ∧
    (∀ k < m, st.mem (Z + k) =
      if k < j ∧ X.mem (4 * k) ≠ X.mem (4 * k + 1) then 1 else X.mem (Z + k)) ∧
    st.regs 30 = if ∃ k < j, X.mem (4 * k) ≠ X.mem (4 * k + 1) then 1 else 0

lemma lay_facts (hL : MLay w₀ w n m Bc Bb Co A Z) :
    4 * m ≤ A ∧ A + 2 * m ≤ Bb ∧ Bb + n ≤ Co ∧ Co + 2 * m ≤ Bc ∧ Bc + 3 * n + 4 * m + 2 < 2 ^ w₀ ∧
      2 ^ w₀ ≤ Z ∧ Z + m + 2 < 2 ^ w :=
  ⟨hL.lay.hA, hL.lay.hBb, hL.lay.hCo, hL.lay.hBc, hL.lay.hW, hL.hZ, hL.hW⟩

theorem flagBody_T (hL : MLay w₀ w n m Bc Bb Co A Z) (X : State) (j : ℕ) (hj : j < m) :
    Triple w p ω (FJ m Z X j) flagBody (fun o st => o = .normal ∧ FJ m Z X (j + 1) st) 40 := by
  classical
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h21, h31, -, h32, hreg, hrm, hfr, hfl, h30⟩ := hst
  obtain ⟨_, _, _, _, W0, hZ, hW⟩ := lay_facts hL
  have m0 : st.mem (4 * j + 0) = X.mem (4 * j) := hfr _ (Or.inl (by omega))
  have m1 : st.mem (4 * j + 1) = X.mem (4 * j + 1) := hfr _ (Or.inl (by omega))
  have e0 := h4_eval (w := w) st (off := 0) h31 (by omega)
  have e1 := h4_eval (w := w) st (off := 1) h31 (by omega)
  rw [m0] at e0; rw [m1] at e1
  have ec := KKTFull.eval_bin (w := w) .eq st e0 e1 (by simp only [BinOp.eval]; split_ifs <;> omega)
  have hinc : ∀ st' : State, st'.regs 31 = j →
      (Expr.bin .add (.reg 31) (.const 1)).eval w st' = some (j + 1) :=
    fun st' h => inc_eval st' h (by omega)
  by_cases heq : X.mem (4 * j) = X.mem (4 * j + 1)
  · have hv : BinOp.eval .eq (X.mem (4 * j)) (X.mem (4 * j + 1)) = 1 := by simp [BinOp.eval, heq]
    rw [hv] at ec
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_condT ec one_ne_zero CCLin.T_nop)
      (CCLin.T_fin (CCLin.T_assign (hinc st h31)) ?_)) ?_
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, hrm, hfr, ?_, ?_⟩
      · simp [Function.update_apply, h21]
      · simp
      · omega
      · simp [Function.update_apply, h32]
      · intro r h1 h2; simp [Function.update_apply, h2, hreg r h1 h2]
      · intro k hk
        simp only
        rw [hfl k hk]
        by_cases hkj : k = j
        · subst hkj; simp [heq]
        · have : k < j + 1 ↔ k < j := by omega
          simp only [this]
      · simp only [Function.update_apply, show (30 : ℕ) ≠ 31 by norm_num, ↓reduceIte, h30]
        have : (∃ k < j + 1, X.mem (4 * k) ≠ X.mem (4 * k + 1)) ↔
            ∃ k < j, X.mem (4 * k) ≠ X.mem (4 * k + 1) := by
          rw [ex_succ]; simp [heq]
        simp only [this]
    · simp [h4, Expr.size]
  · have hv : BinOp.eval .eq (X.mem (4 * j)) (X.mem (4 * j + 1)) = 0 := by simp [BinOp.eval, heq]
    rw [hv] at ec
    have za := zj_eval (w := w) st h32 h31 (by omega)
    set st1 : State := wmem st (Z + j) 1 with hst1
    set st2 : State := { st1 with regs := Function.update st1.regs 30 1 } with hst2
    have hc1 : (Expr.const 1).eval w st1 = some 1 := KKTFull.eval_const st1 (by omega)
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_condF ec
      (CCLin.T_seq (CCLin.T_store za (KKTFull.eval_const st (by omega)))
        (CCLin.T_assign hc1)))
      (CCLin.T_fin (CCLin.T_assign (st := st2) (hinc st2 (by simp [st2, st1, wmem, h31]))) ?_)) ?_
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [st2, st1, wmem, Function.update_apply, h21]
      · simp
      · omega
      · simp [st2, st1, wmem, Function.update_apply, h32]
      · intro r h1 h2; simp [st2, st1, wmem, Function.update_apply, h1, h2, hreg r h1 h2]
      · simp [st2, st1, wmem, hrm]
      · intro a ha
        simp only [st2, st1, wmem]
        rw [Function.update_of_ne (by omega)]; exact hfr a ha
      · intro k hk
        simp only [st2, st1, wmem]
        by_cases hkj : k = j
        · subst hkj; simp [heq]
        · rw [Function.update_of_ne (by omega), hfl k hk]
          have : k < j + 1 ↔ k < j := by omega
          simp only [this]
      · simp only [st2, st1, wmem, Function.update_apply, show (30 : ℕ) ≠ 31 by norm_num, ↓reduceIte]
        have : ∃ k < j + 1, X.mem (4 * k) ≠ X.mem (4 * k + 1) := ⟨j, by omega, heq⟩
        simp only [this, ↓reduceIte]
    · simp [h4, Expr.size]

theorem flagPass_T (hL : MLay w₀ w n m Bc Bb Co A Z) (X : State) (h21 : X.regs 21 = m)
    (h32 : X.regs 32 = Z) :
    Triple w p ω (· = X) flagPass (fun o st => o = .normal ∧ FJ m Z X m st) (m * 44 + 12) := by
  classical
  obtain ⟨_, _, _, _, W0, hZ, hW⟩ := lay_facts hL
  have hw1 : 1 < 2 ^ w := by omega
  have hloop := for_triple (w := w) (p := p) (ω := ω) (J := FJ m Z X) (r := 31) (rb := 21) (N := m)
    (body := flagBody) (b := 40) hw1 (fun j x hx => ⟨hx.2.1, hx.1⟩)
    (fun j hj => flagBody_T hL X j hj)
  set X1 : State := { X with regs := Function.update X.regs 31 0 } with hX1
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (KKTFull.eval_const X (k := 0) (by omega)))
    (CCLin.T_seq (CCLin.T_assign (st := X1) (KKTFull.eval_const X1 (k := 0) (by omega)))
      (triple_conseq hloop (fun x hx => ?_) (fun o x h => h) le_rfl))) ?_
  · subst hx
    refine ⟨?_, ?_, by omega, ?_, ?_, ?_, fun a _ => rfl, fun k _ => by simp [X1], by simp⟩
    · simp [X1, h21]
    · simp [X1]
    · simp [X1, h32]
    · intro r h1 h2; simp [X1, Function.update_apply, h1, h2]
    · rfl
  · simp [Expr.size]; omega

end FlagPass

/-! ### The copy pass -/

section CopyPass

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Bb Co A Z : ℕ}

/-- The copy pass invariant (`Y` is the state before the pass). -/
def CJ (m A Co : ℕ) (Y : State) (j : ℕ) (st : State) : Prop :=
  st.regs 21 = m ∧ st.regs 31 = j ∧ j ≤ m ∧ st.regs 24 = Co ∧ st.regs 25 = A ∧
    (∀ r, r ≠ 31 → st.regs r = Y.regs r) ∧ st.rmem = Y.rmem ∧
    (∀ a, (a < A ∨ A + 2 * j ≤ a) → st.mem a = Y.mem a) ∧
    ∀ k < j, st.mem (A + 2 * k) = Y.mem (Co + 2 * k) ∧ st.mem (A + 2 * k + 1) = Y.mem (Co + 2 * k + 1)

theorem copyBody_T (hL : MLay w₀ w n m Bc Bb Co A Z) (Y : State) (j : ℕ) (hj : j < m) :
    Triple w p ω (CJ m A Co Y j) copyBody (fun o st => o = .normal ∧ CJ m A Co Y (j + 1) st) 40 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h21, h31, -, h24, h25, hreg, hrm, hfr, hcp⟩ := hst
  obtain ⟨hA, hBb, hCo, hBc, W0, hZ, hW⟩ := lay_facts hL
  have c0 : st.mem (Co + 2 * j + 0) = Y.mem (Co + 2 * j) := hfr _ (Or.inr (by omega))
  have c1 : st.mem (Co + 2 * j + 1) = Y.mem (Co + 2 * j + 1) := hfr _ (Or.inr (by omega))
  have ea0 := ad_eval (w := w) st (off := 0) h25 h31 (by omega)
  have ec0 := ad_eval (w := w) st (off := 0) h24 h31 (by omega)
  set st1 : State := wmem st (A + 2 * j + 0) (Y.mem (Co + 2 * j)) with hst1
  have ea1 := ad_eval (w := w) st1 (off := 1) h25 h31 (by omega)
  have ec1 := ad_eval (w := w) st1 (off := 1) h24 h31 (by omega)
  have c1' : st1.mem (Co + 2 * j + 1) = Y.mem (Co + 2 * j + 1) := by
    simp only [st1, wmem]; rw [Function.update_of_ne (by omega)]; exact c1
  set st2 : State := wmem st1 (A + 2 * j + 1) (Y.mem (Co + 2 * j + 1)) with hst2
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store ea0 (by rw [KKTFull.eval_load st ec0, c0]))
    (CCLin.T_seq (CCLin.T_store ea1 ((KKTFull.eval_load st1 ec1).trans (congrArg some c1')))
      (CCLin.T_fin (CCLin.T_assign (st := st2) (inc_eval (j := j) st2 (by simp [st2, st1, wmem, h31]) (by omega)))
        ?_))) ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [st2, st1, wmem, Function.update_apply, h21]
    · simp
    · omega
    · simp [st2, st1, wmem, Function.update_apply, h24]
    · simp [st2, st1, wmem, Function.update_apply, h25]
    · intro r hr; simp [st2, st1, wmem, Function.update_apply, hr, hreg r hr]
    · simp [st2, st1, wmem, hrm]
    · intro a ha
      simp only [st2, st1, wmem]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hfr a (by omega)
    · intro k hk
      simp only [st2, st1, wmem]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨a1, a2⟩ := hcp k hk
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact a1
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact a2
      · refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; simp
        · simp
  · simp [ad, Expr.size]

theorem copyPass_T (hL : MLay w₀ w n m Bc Bb Co A Z) (Y : State) (h21 : Y.regs 21 = m)
    (h24 : Y.regs 24 = Co) (h25 : Y.regs 25 = A) :
    Triple w p ω (· = Y) copyPass (fun o st => o = .normal ∧ CJ m A Co Y m st) (m * 44 + 8) := by
  obtain ⟨_, _, _, _, W0, hZ, hW⟩ := lay_facts hL
  have hw1 : 1 < 2 ^ w := by omega
  have hloop := for_triple (w := w) (p := p) (ω := ω) (J := CJ m A Co Y) (r := 31) (rb := 21)
    (N := m) (body := copyBody) (b := 40) hw1 (fun j x hx => ⟨hx.2.1, hx.1⟩)
    (fun j hj => copyBody_T hL Y j hj)
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (KKTFull.eval_const Y (k := 0) (by omega)))
      (triple_conseq hloop (fun x hx => ?_) (fun o x h => h) le_rfl)) ?_
  · subst hx
    refine ⟨?_, ?_, by omega, ?_, ?_, ?_, rfl, fun a _ => rfl, fun k hk => absurd hk (by omega)⟩
    · simp [Function.update_apply, h21]
    · simp [Function.update_apply]
    · simp [Function.update_apply, h24]
    · simp [Function.update_apply, h25]
    · intro r hr; simp [Function.update_apply, hr]
  · simp [Expr.size]; omega

end CopyPass

/-! ### Clearing the flags -/

section ZeroPass

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Bb Co A Z : ℕ}

/-- The clearing invariant. -/
def ZJ (m Z : ℕ) (X : State) (j : ℕ) (st : State) : Prop :=
  st.regs 21 = m ∧ st.regs 31 = j ∧ j ≤ m ∧ st.regs 32 = Z ∧
    (∀ r, r ≠ 31 → st.regs r = X.regs r) ∧ st.rmem = X.rmem ∧
    (∀ a, (a < Z ∨ Z + j ≤ a) → st.mem a = X.mem a) ∧ ∀ k < j, st.mem (Z + k) = 0

theorem zeroBody_T (hL : MLay w₀ w n m Bc Bb Co A Z) (X : State) (j : ℕ) (hj : j < m) :
    Triple w p ω (ZJ m Z X j) zeroBody (fun o st => o = .normal ∧ ZJ m Z X (j + 1) st) 20 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h21, h31, -, h32, hreg, hrm, hfr, hz⟩ := hst
  obtain ⟨_, _, _, _, W0, hZ, hW⟩ := lay_facts hL
  have za := zj_eval (w := w) st h32 h31 (by omega)
  set st1 : State := wmem st (Z + j) 0 with hst1
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store za (KKTFull.eval_const st (k := 0) (by omega)))
    (CCLin.T_fin (CCLin.T_assign (st := st1) (inc_eval (j := j) st1 (by simp [st1, wmem, h31])
      (by omega))) ?_)) ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [st1, wmem, Function.update_apply, h21]
    · simp
    · omega
    · simp [st1, wmem, Function.update_apply, h32]
    · intro r hr; simp [st1, wmem, Function.update_apply, hr, hreg r hr]
    · simp [st1, wmem, hrm]
    · intro a ha
      simp only [st1, wmem]
      rw [Function.update_of_ne (by omega)]; exact hfr a (by omega)
    · intro k hk
      simp only [st1, wmem]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [Function.update_of_ne (by omega)]; exact hz k hk
      · simp
  · simp [Expr.size]

end ZeroPass

/-! ### The round invariant and the round -/

section Main

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Bb Co A Z : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ} {T : Finset (Fin m)}

/-- The flagged edges. -/
def Fl (m Z : ℕ) (mem : ℕ → ℕ) : Finset (Fin m) := univ.filter fun k : Fin m => mem (Z + k) = 1

/-- The loop invariant with measure `μ`: the current graph is `G.quotient π`, `π` has the fibres
of the flagged edges, which lie in `T`; while `go` is set the measure bounds `mu (nonIso _)`, and
once it is cleared every edge is a loop. -/
def Head (n m Bc Bb Co A Z : ℕ) (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (T : Finset (Fin m))
    (μ : ℕ) (st : State) : Prop :=
  ∃ c, ∃ π : Fin n → Fin c, Function.Surjective π ∧ Base c m Bc Bb Co A st ∧ st.regs 32 = Z ∧
    (∀ j : Fin m, st.mem (A + 2 * j) = π (G.ends j).1 ∧ st.mem (A + 2 * j + 1) = π (G.ends j).2) ∧
    (∀ j : Fin m, st.rmem j = R j) ∧
    (∀ k < m, st.mem (Z + k) = 0 ∨ st.mem (Z + k) = 1) ∧
    (∀ u v, π u = π v ↔ G.Joined (Fl m Z st.mem) u v) ∧ Fl m Z st.mem ⊆ T ∧
    ((st.regs 30 = 1 ∧ mu (nonIso (G.quotient π)) ≤ μ) ∨
      (st.regs 30 = 0 ∧ ∀ f : Fin m, π (G.ends f).1 = π (G.ends f).2))

/-- **One round.** -/
theorem round_T (hL : MLay w₀ w n m Bc Bb Co A Z) (hT : G.IsMaxSTOn univ (W R) T)
    (hw : Set.InjOn (W R) ((univ : Finset (Fin m)) : Set (Fin m))) (μ : ℕ) (st : State)
    (hI : Head n m Bc Bb Co A Z G R T μ st) (hgo : st.regs 30 ≠ 0) :
    Triple w p ω (· = st) roundBody
      (fun o st' => o = .normal ∧ ∃ μ' < μ, Head n m Bc Bb Co A Z G R T μ' st')
      (366 * n + 1200 * m + 200) := by
  classical
  obtain ⟨c, π, hs, ⟨h20, h21, h22, h23, h24, h25⟩, h32, hAr, hR, h01, hπ, hFT, hgo'⟩ := hI
  have hμ : mu (nonIso (G.quotient π)) ≤ μ := by
    rcases hgo' with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h hgo
  have hcn : c ≤ n := by simpa using Fintype.card_le_of_surjective π hs
  obtain ⟨hA, hBb, hCo, hBc, W0, hZ, hW⟩ := lay_facts hL
  have Lc : Lay w₀ c m Bc Bb Co A := ⟨hA, hBb, by omega, hBc, by omega⟩
  have p0 : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hL.hle
  set Q := G.quotient π with hQ
  set st1 : State := { st with regs := Function.update st.regs 9 0 } with hst1
  have r1 : ∀ r, r ≠ 9 → st1.regs r = st.regs r := fun r hr => by
    simp [st1, Function.update_apply, hr]
  have hstep := stepF (p := p) (ω := ω) (G := Q) (R := R) hL.hle Lc st1
  -- the rest of the round, from any state after the step
  have hrest : Triple w p ω (fun st2 => FinalH c m Bc Co Q R st2 ∧
      (∀ x, 2 ^ w₀ ≤ x → st2.mem x = st1.mem x) ∧ st2.rmem = st1.rmem ∧
      ∀ r, (20 ≤ r ∧ r ≤ 25) ∨ 30 ≤ r → st2.regs r = st1.regs r)
      (.seq flagPass (.seq copyPass (.assign 20 (.reg 5))))
      (fun o st' => o = .normal ∧ ∃ μ' < μ, Head n m Bc Bb Co A Z G R T μ' st')
      (m * 88 + 26) := by
    refine Boruvka.lift fun st2 ⟨⟨⟨c', π₂, h5, _, hs₂, hπ₂, hout⟩, hE⟩, hmem2, hrm2, hreg2⟩ => ?_
    have g2 : ∀ r, (20 ≤ r ∧ r ≤ 25) ∨ 30 ≤ r → st2.regs r = st.regs r := fun r hr => by
      rw [hreg2 r hr, r1 r (by omega)]
    have hf := flagPass_T (p := p) (ω := ω) hL st2 (by rw [g2 21 (by omega)]; exact h21)
      (by rw [g2 32 (by omega)]; exact h32)
    refine triple_cost_mono (triple_seq hf (B₂ := m * 44 + 11) (Boruvka.lift fun st3 hF3 => ?_))
      (by omega)
    obtain ⟨f21, -, -, f32, freg, frm, ffr, ffl, f30⟩ := hF3
    have hc := copyPass_T (p := p) (ω := ω) hL st3 f21
      (by rw [freg 24 (by omega) (by omega), g2 24 (by omega)]; exact h24)
      (by rw [freg 25 (by omega) (by omega), g2 25 (by omega)]; exact h25)
    refine triple_cost_mono (triple_seq hc (B₂ := 2) (Boruvka.lift fun st4 hC4 => ?_)) (by omega)
    obtain ⟨c21, -, -, c24, c25, creg, crm, cfr, ccp⟩ := hC4
    refine CCLin.T_fin (CCLin.T_assign (v := st4.regs 5) rfl) ⟨rfl, ?_⟩
    -- the facts about the final state
    set st5 : State := { st4 with regs := Function.update st4.regs 20 (st4.regs 5) } with hst5
    have e5 : st4.regs 5 = c' := by
      rw [creg 5 (by omega), freg 5 (by omega) (by omega), h5]
    have g5 : ∀ r, r ≠ 20 → r ≠ 30 → r ≠ 31 → ((20 ≤ r ∧ r ≤ 25) ∨ 30 ≤ r) →
        st5.regs r = st.regs r := fun r h1 h2 h3 h4 => by
      simp only [st5, Function.update_apply, h1, ↓reduceIte]
      rw [creg r h3, freg r h2 h3, g2 r h4]
    have m5 : st5.mem = st4.mem := rfl
    -- flags
    have hflag : ∀ k : Fin m, st5.mem (Z + k) =
        if k ∈ sel Q R then 1 else st.mem (Z + k) := by
      intro k
      rw [m5, cfr _ (Or.inr (by omega)), ffl k k.2]
      have hsel : (st2.mem (4 * k) ≠ st2.mem (4 * k + 1)) ↔ k ∈ sel Q R := by
        rw [Ne, sel_iff_H hE k, not_not]
      have hz : st2.mem (Z + k) = st.mem (Z + k) := by
        rw [hmem2 _ (by omega)]
      by_cases hk : k ∈ sel Q R
      · simp [hk, hsel.2 hk]
      · have : ¬(st2.mem (4 * k) ≠ st2.mem (4 * k + 1)) := fun h => hk (hsel.1 h)
        simp [hk, this, hz]
    have hFl : Fl m Z st5.mem = sel Q R ∪ Fl m Z st.mem := by
      ext k
      simp only [Fl, mem_filter, mem_univ, true_and, mem_union, hflag k]
      by_cases hk : k ∈ sel Q R <;> simp [hk]
    have hπ' : ∀ u v, π₂ (π u) = π₂ (π v) ↔ G.Joined (Fl m Z st5.mem) u v := by
      intro u v; rw [hFl]; exact comp_fibres (G := G) hπ hπ₂ u v
    have hFT' : Fl m Z st5.mem ⊆ T := by
      rw [hFl]; exact union_subset (sel_sub_T hT hw hFT hπ) hFT
    have h01' : ∀ k < m, st5.mem (Z + k) = 0 ∨ st5.mem (Z + k) = 1 := by
      intro k hk
      have := hflag ⟨k, hk⟩
      simp only at this
      rw [this]; split_ifs
      · right; rfl
      · exact h01 k hk
    have hA5 : ∀ j : Fin m, st5.mem (A + 2 * j) = (π₂ ∘ π) (G.ends j).1 ∧
        st5.mem (A + 2 * j + 1) = (π₂ ∘ π) (G.ends j).2 := by
      intro j
      obtain ⟨a1, a2⟩ := ccp j j.2
      obtain ⟨o1, o2⟩ := hout j
      refine ⟨?_, ?_⟩
      · rw [m5, a1, ffr _ (Or.inl (by omega)), o1]; rfl
      · rw [m5, a2, ffr _ (Or.inl (by omega)), o2]; rfl
    have hR5 : ∀ j : Fin m, st5.rmem j = R j := fun j => by
      rw [show st5.rmem = st4.rmem from rfl, crm, frm, hrm2]; exact hR j
    have hB5 : Base c' m Bc Bb Co A st5 := by
      refine ⟨by simp [st5, e5], ?_, ?_, ?_, ?_, ?_⟩
      · rw [g5 21 (by omega) (by omega) (by omega) (by omega)]; exact h21
      · rw [g5 22 (by omega) (by omega) (by omega) (by omega)]; exact h22
      · rw [g5 23 (by omega) (by omega) (by omega) (by omega)]; exact h23
      · rw [g5 24 (by omega) (by omega) (by omega) (by omega)]; exact h24
      · rw [g5 25 (by omega) (by omega) (by omega) (by omega)]; exact h25
    have h32' : st5.regs 32 = Z := by
      rw [g5 32 (by omega) (by omega) (by omega) (by omega)]; exact h32
    have h30' : st5.regs 30 = if ∃ k < m, st2.mem (4 * k) ≠ st2.mem (4 * k + 1) then 1 else 0 := by
      simp only [st5, Function.update_apply, show (30 : ℕ) ≠ 20 by norm_num, ↓reduceIte]
      rw [creg 30 (by omega), f30]
    have hqq : G.quotient (π₂ ∘ π) = Q.quotient π₂ := rfl
    by_cases hne : ∃ k : Fin m, k ∈ sel Q R
    · obtain ⟨k0, hk0⟩ := hne
      have hex : ∃ k < m, st2.mem (4 * k) ≠ st2.mem (4 * k + 1) :=
        ⟨k0, k0.2, fun h => (sel_iff_H hE k0).1 h hk0⟩
      refine ⟨mu (nonIso (G.quotient (π₂ ∘ π))), ?_, c', π₂ ∘ π, hs₂.comp hs, hB5, h32', hA5,
        hR5, h01', hπ', hFT', Or.inl ⟨by rw [h30']; simp only [hex, ↓reduceIte], le_rfl⟩⟩
      rw [hqq]
      exact (mu_lt (nonIso_pos hk0) (halve hπ₂)).trans_le hμ
    · have hnone : ∀ s : Fin m, s ∉ sel Q R := fun s hs' => hne ⟨s, hs'⟩
      have hnex : ¬∃ k < m, st2.mem (4 * k) ≠ st2.mem (4 * k + 1) := by
        rintro ⟨k, hk, h⟩
        exact hnone ⟨k, hk⟩ (by
          by_contra hn
          exact h ((sel_iff_H hE ⟨k, hk⟩).2 hn))
      refine ⟨0, lt_of_lt_of_le (mu_pos _) hμ, c', π₂ ∘ π, hs₂.comp hs, hB5, h32', hA5, hR5, h01',
        hπ', hFT', Or.inr ⟨by rw [h30']; simp only [hnex, ↓reduceIte], fun f => ?_⟩⟩
      have := loops_of_sel hnone f
      simp only [Function.comp_apply]
      exact congrArg π₂ this
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (KKTFull.eval_const st (k := 0) (by omega)))
    (triple_seq (triple_conseq hstep (fun x hx => ⟨hx, ?_, ?_, ?_, ?_⟩) (fun o x h => h) le_rfl)
      hrest)) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r1 20 (by omega)]; exact h20
    · rw [r1 21 (by omega)]; exact h21
    · rw [r1 22 (by omega)]; exact h22
    · rw [r1 23 (by omega)]; exact h23
    · rw [r1 24 (by omega)]; exact h24
    · rw [r1 25 (by omega)]; exact h25
  · intro j; exact hAr j
  · intro j; exact hR j
  · simp [st1]
  · have := Nat.mul_le_mul_left 366 hcn
    simp [Expr.size]; omega

/-! ### The whole program -/

/-- **The iterated Borůvka maximum spanning forest.** From the input layout, with distinct
weights and `T` the maximum spanning tree, the program halts with `OUT[k] = 1` iff `k ∈ T` and
`OUT[k] = 0` otherwise; cost `O((m + n) log n)`. -/
theorem msfB_triple (hL : MLay w₀ w n m Bc Bb Co A Z) (hT : G.IsMaxSTOn univ (W R) T)
    (hw : Set.InjOn (W R) ((univ : Finset (Fin m)) : Set (Fin m))) :
    Triple w p ω (fun st => Base n m Bc Bb Co A st ∧ st.regs 32 = Z ∧
        (∀ j : Fin m, st.mem (A + 2 * j) = (G.ends j).1 ∧ st.mem (A + 2 * j + 1) = (G.ends j).2) ∧
        ∀ j : Fin m, st.rmem j = R j)
      msfB (fun o st => o = .normal ∧ ∀ k : Fin m, st.mem (Z + k) = if k ∈ T then 1 else 0)
      ((Nat.log 2 n + 2) * (366 * n + 1200 * m + 202) + 24 * m + 20) := by
  classical
  refine Boruvka.lift fun X ⟨⟨h20, h21, h22, h23, h24, h25⟩, h32, hin, hR⟩ => ?_
  obtain ⟨hA, hBb, hCo, hBc, W0, hZ, hW⟩ := lay_facts hL
  have hw1 : 1 < 2 ^ w := by omega
  have hz := for_triple (w := w) (p := p) (ω := ω) (J := ZJ m Z X) (r := 31) (rb := 21) (N := m)
    (body := zeroBody) (b := 20) hw1 (fun j x hx => ⟨hx.2.1, hx.1⟩)
    (fun j hj => zeroBody_T hL X j hj)
  set μ₀ := mu (nonIso (G.quotient (id : Fin n → Fin n)))
  have hμ₀ : μ₀ ≤ Nat.log 2 n + 2 := mu_le (nonIso_le _)
  have hwhile := MatulaFull.triple_while (w := w) (p := p) (ω := ω) (I := Head n m Bc Bb Co A Z G R T)
    (e := .reg 30) (body := roundBody) (b := 366 * n + 1200 * m + 200)
    (fun μ st _ => ⟨st.regs 30, rfl⟩)
    (fun μ st hI ⟨v, hv, hv0⟩ => round_T hL hT hw μ st hI (by
      simp only [reg_eval, Option.some.injEq] at hv; rw [hv]; exact hv0)) μ₀
  set X1 : State := { X with regs := Function.update X.regs 31 0 } with hX1
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (KKTFull.eval_const X (k := 0) (by omega)))
    (triple_seq (triple_conseq hz (fun x hx => ?_) (fun o x h => h) le_rfl)
      (triple_seq (Boruvka.lift fun Y hY => CCLin.T_fin
        (CCLin.T_assign (st := Y) (KKTFull.eval_const Y (k := 1) (by omega))) ⟨rfl, ?_⟩)
        (triple_conseq hwhile (fun x hx => hx) (fun o x ⟨ho, μ', hI, he⟩ => ⟨ho, ?_⟩) le_rfl))))
    ?_
  · subst hx
    refine ⟨?_, ?_, by omega, ?_, ?_, rfl, fun a _ => rfl, fun k hk => absurd hk (by omega)⟩
    · simp [X1, h21]
    · simp [X1]
    · simp [X1, h32]
    · intro r hr; simp [X1, Function.update_apply, hr]
  · -- the initial invariant
    obtain ⟨y21, -, -, y32, yreg, yrm, yfr, yz⟩ := hY
    set Y1 : State := { Y with regs := Function.update Y.regs 30 1 } with hY1
    have g : ∀ r, r ≠ 30 → r ≠ 31 → Y1.regs r = X.regs r := fun r h1 h2 => by
      simp only [Y1, Function.update_apply, h1, ↓reduceIte]; exact yreg r h2
    have hz0 : ∀ k < m, Y1.mem (Z + k) = 0 := yz
    have hFl : Fl m Z Y1.mem = ∅ := by
      ext k; simp only [Fl, mem_filter, mem_univ, true_and, hz0 k k.2]; simp
    refine ⟨n, id, Function.surjective_id, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun j => ?_, fun j => ?_,
      fun k hk => Or.inl (hz0 k hk), ?_, by rw [hFl]; exact empty_subset _,
      Or.inl ⟨by simp [Y1], le_rfl⟩⟩
    · rw [g 20 (by omega) (by omega)]; exact h20
    · rw [g 21 (by omega) (by omega)]; exact h21
    · rw [g 22 (by omega) (by omega)]; exact h22
    · rw [g 23 (by omega) (by omega)]; exact h23
    · rw [g 24 (by omega) (by omega)]; exact h24
    · rw [g 25 (by omega) (by omega)]; exact h25
    · rw [g 32 (by omega) (by omega)]; exact h32
    · rw [show Y1.mem = Y.mem from rfl, yfr _ (Or.inl (by omega)), yfr _ (Or.inl (by omega))]
      exact hin j
    · rw [show Y1.rmem = Y.rmem from rfl, yrm]; exact hR j
    · intro u v; rw [hFl]; exact joined_empty_iff u v
  · -- the exit
    obtain ⟨c, π, -, -, -, -, -, h01, hπ, hFT, hgo⟩ := hI
    have h30 : x.regs 30 = 0 := by simpa [reg_eval] using he
    rcases hgo with ⟨h1, -⟩ | ⟨-, hl⟩
    · rw [h30] at h1; exact absurd h1 (by norm_num)
    have hTF := T_eq_of_loops hT hw hFT hπ hl
    intro k
    rw [hTF]
    simp only [Fl, mem_filter, mem_univ, true_and]
    rcases h01 k k.2 with h | h <;> simp [h]
  · have := Nat.mul_le_mul_right (366 * n + 1200 * m + 202) hμ₀
    simp [Expr.size]
    nlinarith

end Main

end

end ExactMinCut.Model.Programs.BoruvkaMSF

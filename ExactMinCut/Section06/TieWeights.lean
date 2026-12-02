import Mathlib
import ExactMinCut.Model.Programs.BoruvkaMSF
import ExactMinCut.Section06.Section6Raw2

/-!
# Ties in the maximum spanning tree: lexicographic (capacity, edge index) weights

`msfB` (iterated Borůvka) compares weights only through `upd`: edge `k` replaces the current best
`b − 1 < k` iff `R (b − 1) < R k`. Hence it keeps the *first* of equal-weight edges, i.e. it breaks
ties by edge index. This file makes that precise without any distinct-weights hypothesis.

* `Agree m R κ`: on increasing index pairs below `m`, `R` and `κ` compare the same way.
* `bestP_congr`, `sel_congr`: the Borůvka selection is the same for `R` and any agreeing `κ`.
* `exists_tieWeights`: for every `R` there is such a `κ` (namely `R j − ε·j` for small `ε`) that is
  injective on the edges, and whose maximum spanning trees are maximum spanning trees for `R`
  (subset-sum gap argument).
* `round_T'`, `msfB_triple'`: copies of `round_T`, `msfB_triple` in which the tree `T` is maximum
  for `κ` (injective) while the machine still reads `R`.
* `msfB_tie`: for arbitrary real weights (ties allowed) on a graph with some spanning tree, `msfB`
  outputs the flags of a tree `T` that is a maximum spanning tree for `R`.
-/

namespace ExactMinCut.Model.Programs.BoruvkaMSF

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.Boruvka

set_option linter.unusedSimpArgs false

noncomputable section

section Tie

/-- On increasing index pairs below `m`, `R` and `κ` compare the same way. -/
def Agree (m : ℕ) (R κ : ℕ → ℝ) : Prop := ∀ i j, i < j → j < m → (R i < R j ↔ κ i < κ j)

variable {m : ℕ} {R κ : ℕ → ℝ}

/-- **The Borůvka selection pass is the same for agreeing weights.** -/
lemma bestP_congr (EU EV : ℕ → ℕ) (h : Agree m R κ) :
    ∀ k, k ≤ m → ∀ x, bestP EU EV R k x = bestP EU EV κ k x := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro hk x
    simp only [bestP]
    rw [ih (by omega) x]
    have hb := bestP_le (EU := EU) (EV := EV) (R := κ) k x
    split_ifs
    · unfold upd
      by_cases h0 : bestP EU EV κ k x = 0
      · simp [h0]
      · have := h (bestP EU EV κ k x - 1) k (by omega) (by omega)
        simp [h0, this]
    · rfl

/-- **The selected edges are the same for agreeing weights.** -/
lemma sel_congr {n : ℕ} (h : Agree m R κ) (Q : Multigraph (Fin n) (Fin m)) : sel Q R = sel Q κ := by
  have hb : ∀ x, bestP (EU Q) (EV Q) R m x = bestP (EU Q) (EV Q) κ m x :=
    bestP_congr _ _ h m le_rfl
  simp only [sel, selP, hb]

lemma sum_idx_le (A : Finset (Fin m)) : ∑ e ∈ A, ((e : ℕ) : ℝ) ≤ (m : ℝ) * m := by
  calc ∑ e ∈ A, ((e : ℕ) : ℝ) ≤ ∑ _e ∈ A, (m : ℝ) :=
        sum_le_sum fun e _ => by exact_mod_cast e.isLt.le
    _ = A.card * (m : ℝ) := by simp
    _ ≤ (m : ℝ) * m := by
        gcongr
        have := card_le_univ A
        simp only [Fintype.card_fin] at this
        exact_mod_cast this

/-- **Tie-breaking weights.** For every `R` there is `κ` agreeing with `R` on increasing pairs,
injective on the edges, and such that every `κ`-sum comparison of edge sets implies the same
`R`-sum comparison. -/
theorem exists_tieWeights (R : ℕ → ℝ) (m : ℕ) : ∃ κ : ℕ → ℝ, Agree m R κ ∧
    Set.InjOn (W (m := m) κ) ((univ : Finset (Fin m)) : Set (Fin m)) ∧
    ∀ T T' : Finset (Fin m), ∑ e ∈ T', W κ e ≤ ∑ e ∈ T, W κ e →
      ∑ e ∈ T', W R e ≤ ∑ e ∈ T, W R e := by
  classical
  set f : Finset (Fin m) × Finset (Fin m) → ℝ := fun q => ∑ e ∈ q.1, W R e - ∑ e ∈ q.2, W R e
  set S := (univ.image f).filter (fun x => 0 < x)
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ x := by
    by_cases hS : S.Nonempty
    · exact ⟨S.min' hS, (mem_filter.1 (S.min'_mem hS)).2, fun x hx => S.min'_le x hx⟩
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hS⟩
  have hgap : ∀ A B : Finset (Fin m), ∑ e ∈ B, W R e < ∑ e ∈ A, W R e →
      δ ≤ ∑ e ∈ A, W R e - ∑ e ∈ B, W R e := fun A B hAB =>
    hδS _ (mem_filter.2 ⟨mem_image.2 ⟨(A, B), mem_univ _, rfl⟩, sub_pos.2 hAB⟩)
  set ε : ℝ := δ / ((m : ℝ) * m + 1) with hεdef
  have hden : (0 : ℝ) < (m : ℝ) * m + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεm : ε * ((m : ℝ) * m) < δ := by
    have : ε * ((m : ℝ) * m + 1) = δ := by rw [hεdef]; field_simp
    nlinarith
  -- single-edge gaps
  have hpair : ∀ i j : Fin m, R i < R j → ε * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) < R j - R i := by
    intro i j hij
    have h1 := hgap {j} {i} (by simpa [W] using hij)
    simp only [sum_singleton, W] at h1
    have hjm : ((j : ℕ) : ℝ) ≤ (m : ℝ) * m := by
      have : ((j : ℕ) : ℝ) < m := by exact_mod_cast j.isLt
      have hm1 : (1 : ℝ) ≤ m := by
        have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := by positivity
        have h2 : (1 : ℕ) ≤ m := by have := j.isLt; omega
        exact_mod_cast h2
      nlinarith
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := by positivity
    have : ε * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤ ε * ((m : ℝ) * m) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  refine ⟨fun j => R j - ε * j, fun i j hij hjm => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · have := hpair ⟨i, by omega⟩ ⟨j, hjm⟩ h
    simp only at this ⊢
    linarith
  · by_contra hn
    have hle : R j ≤ R i := not_lt.1 hn
    have : (i : ℝ) < j := by exact_mod_cast hij
    nlinarith
  · intro a _ b _ hab
    simp only [W] at hab
    rcases lt_trichotomy (R a) (R b) with h | h | h
    · have := hpair a b h; linarith
    · have : ε * ((a : ℕ) : ℝ) = ε * ((b : ℕ) : ℝ) := by linarith
      have := mul_left_cancel₀ hε.ne' this
      exact Fin.ext (by exact_mod_cast this)
    · have := hpair b a h; linarith
  · intro T T' hle
    by_contra hn
    have hlt : ∑ e ∈ T, W R e < ∑ e ∈ T', W R e := lt_of_not_ge hn
    have hg := hgap T' T hlt
    have expand : ∀ A : Finset (Fin m), ∑ e ∈ A, W (fun j => R j - ε * j) e =
        ∑ e ∈ A, W R e - ε * ∑ e ∈ A, ((e : ℕ) : ℝ) := by
      intro A; simp only [W, sum_sub_distrib, mul_sum]
    rw [expand, expand] at hle
    have h1 := sum_idx_le T'
    have h0 : (0 : ℝ) ≤ ∑ e ∈ T, ((e : ℕ) : ℝ) := sum_nonneg fun e _ => by positivity
    have : ε * ∑ e ∈ T', ((e : ℕ) : ℝ) ≤ ε * ((m : ℝ) * m) := mul_le_mul_of_nonneg_left h1 hε.le
    have : 0 ≤ ε * ∑ e ∈ T, ((e : ℕ) : ℝ) := mul_nonneg hε.le h0
    linarith

/-- A `κ`-maximum spanning tree is an `R`-maximum spanning tree, when `κ`-sum comparisons imply
`R`-sum comparisons. -/
lemma isMaxSTOn_of_sums {n : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : Finset (Fin m)}
    (hsum : ∀ T T' : Finset (Fin m), ∑ e ∈ T', W κ e ≤ ∑ e ∈ T, W κ e →
      ∑ e ∈ T', W R e ≤ ∑ e ∈ T, W R e)
    (hT : G.IsMaxSTOn univ (W κ) T) : G.IsMaxSTOn univ (W R) T :=
  ⟨hT.1, hT.2.1, fun T' hT' hsp => hsum T T' (hT.2.2 T' hT' hsp)⟩

end Tie

/-! ### The round and the program with tie-breaking weights -/

section Main

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Bb Co A Z : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ} {T : Finset (Fin m)}

/-- **One round.** -/
theorem round_T' (hL : MLay w₀ w n m Bc Bb Co A Z) {κ : ℕ → ℝ} (hκ : Agree m R κ) (hT : G.IsMaxSTOn univ (W κ) T)
    (hw : Set.InjOn (W κ) ((univ : Finset (Fin m)) : Set (Fin m))) (μ : ℕ) (st : State)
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
      rw [hFl]; exact union_subset (by rw [sel_congr hκ]; exact sel_sub_T hT hw hFT hπ) hFT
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

/-- **The iterated Borůvka maximum spanning forest.** From the input layout, with distinct
weights and `T` the maximum spanning tree, the program halts with `OUT[k] = 1` iff `k ∈ T` and
`OUT[k] = 0` otherwise; cost `O((m + n) log n)`. -/
theorem msfB_triple' (hL : MLay w₀ w n m Bc Bb Co A Z) {κ : ℕ → ℝ} (hκ : Agree m R κ) (hT : G.IsMaxSTOn univ (W κ) T)
    (hw : Set.InjOn (W κ) ((univ : Finset (Fin m)) : Set (Fin m))) :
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
    (fun μ st hI ⟨v, hv, hv0⟩ => round_T' hL hκ hT hw μ st hI (by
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

/-- **`msfB` with ties.** For arbitrary real weights (ties allowed) on a graph with some spanning
tree, there is a tree `T` that is a maximum spanning tree for `R` (the lexicographic-max tree) such
that `msfB` halts with the flags of `T`. -/
theorem msfB_tie (hL : MLay w₀ w n m Bc Bb Co A Z) (hex : ∃ T₁, G.IsSpanningTree T₁) :
    ∃ T : Finset (Fin m), G.IsMaxSTOn univ (W R) T ∧
    Triple w p ω (fun st => Base n m Bc Bb Co A st ∧ st.regs 32 = Z ∧
        (∀ j : Fin m, st.mem (A + 2 * j) = (G.ends j).1 ∧ st.mem (A + 2 * j + 1) = (G.ends j).2) ∧
        ∀ j : Fin m, st.rmem j = R j)
      msfB (fun o st => o = .normal ∧ ∀ k : Fin m, st.mem (Z + k) = if k ∈ T then 1 else 0)
      ((Nat.log 2 n + 2) * (366 * n + 1200 * m + 202) + 24 * m + 20) := by
  obtain ⟨κ, hκ, hinj, hsum⟩ := exists_tieWeights R m
  obtain ⟨T₁, hT₁⟩ := hex
  obtain ⟨T, hT⟩ := exists_maxSTOn (G := G) (W κ) ⟨T₁, subset_univ _, hT₁⟩
  exact ⟨T, isMaxSTOn_of_sums hsum hT, msfB_triple' hL hκ hT hinj⟩

end Main

end

end ExactMinCut.Model.Programs.BoruvkaMSF

/-! ### Section 6 from the raw graph without distinct capacities -/

namespace ExactMinCut.Section06.TieWeights

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs ExactMinCut.Model.Programs.Boruvka
open ExactMinCut.Section10.DepthRun ExactMinCut.Section06.Section6Raw2

section Stages

variable {w : ℕ} {p : Program} {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- **The maximum-spanning-tree stage with ties.** As `Section6Raw2.msfStage`, for arbitrary real
weights on a graph with a spanning tree: `msfB` halts deterministically with the flags of a tree `T`
that is a maximum spanning tree for the weights. -/
theorem msfStage_tie {wB w₁ Bc Bb Co A Z : ℕ} (hle : w₁ ≤ w)
    (hL : BoruvkaMSF.MLay wB w₁ n m Bc Bb Co A Z) {R : ℕ → ℝ} (hex : ∃ T₁, G.IsSpanningTree T₁)
    (X : State) (hB : Base n m Bc Bb Co A X) (h32 : X.regs 32 = Z) (h9 : X.regs 9 = 0)
    (hin : ∀ j : Fin m, X.mem (A + 2 * j) = (G.ends j).1 ∧ X.mem (A + 2 * j + 1) = (G.ends j).2)
    (hR : ∀ j : Fin m, X.rmem j = R j) :
    ∃ T : Finset (Fin m), G.IsMaxSTOn Finset.univ (W R) T ∧
      ∃ X' c, (∀ ω, runS w p BoruvkaMSF.msfB X ω = some (.normal, X', c)) ∧
      (∀ k : Fin m, X'.mem (Z + k) = if k ∈ T then 1 else 0) ∧
      (∀ a, 2 ^ w₁ ≤ a → X'.mem a = X.mem a) ∧ X'.rmem = X.rmem := by
  obtain ⟨T, hT, htr⟩ :=
    BoruvkaMSF.msfB_tie (w := w₁) (p := p) (ω := fun _ => false) (G := G) (R := R) hL hex
  obtain ⟨N, o, X', c, he, ⟨rfl, hF⟩, -⟩ := htr X ⟨hB, h32, hin, hR⟩
  refine ⟨T, hT, X', c, Section10.DepthInterface.det_runS noFlip_msfB (exec_widen hle N _ _ _ he),
    hF, ?_, rmem_frame N _ X _ X' c he noRStores_msfB⟩
  exact (below_frame (· = 9) N _ X _ X' c he below_msfB
    (by rintro r rfl; rw [h9]; exact Nat.two_pow_pos _)).2

end Stages

section Prefix

open ExactMinCut.Section09.ProcessProgram (setL setRegs)
open ExactMinCut.Section10.DepthInterface (copyStage copyStage_run)

variable {w : ℕ} {p : Program} {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- **The raw prefix with ties** (`Section6Raw2.prefix_run` without distinct capacities): the stored
flags are those of a maximum spanning tree `T` for the capacities (ties broken by edge index). -/
theorem prefix_run_tie {wB w₁ w₂ : ℕ} (h21 : w₂ ≤ w₁) (h1w : w₁ ≤ w) (L : MAOrd.Lay)
    (hok : L.ok n m w₂) {ZE A Bc Bb Co Z : ℕ} (hML : BoruvkaMSF.MLay wB w₁ n m Bc Bb Co A Z)
    (hZE : 2 ^ w₁ ≤ ZE) (hZEw : ZE + 2 * m < 2 ^ w)
    (hlMA : ∀ x ∈ regsMA n m L, x.2 < 2 ^ w) (hlB : ∀ x ∈ regsB n m Bc Bb Co A Z, x.2 < 2 ^ w)
    (hex : ∃ T₁, G.IsSpanningTree T₁) (Y0 : State)
    (hends : ∀ e : Fin m, Y0.mem (ZE + (e + e)) = (G.ends e).1 ∧
      Y0.mem (ZE + (e + e) + 1) = (G.ends e).2)
    (hcap : ∀ e : Fin m, Y0.rmem e = G.cap e) :
    ∃ T : Finset (Fin m), G.IsMaxSTOn Finset.univ G.cap T ∧
    ∃ X0 c, (∀ ω, runS w p (pre0 n m ZE A Bc Bb Co Z L) Y0 ω = some (.normal, X0, c)) ∧
      (∃ ord : Fin n → ℕ, Function.Injective ord ∧ (∀ v, ord v < n) ∧ MAOrder G ord ∧
        (Simple G → ∀ e : Fin m, (G.ends e).1 ≠ (G.ends e).2 →
          X0.rmem (L.LB + e) = Section06.lo G ord e)) ∧
      (∀ e : Fin m, X0.rmem e = G.cap e) ∧
      (∀ k : Fin m, X0.mem (Z + k) = if k ∈ T then 1 else 0) ∧
      (∀ a, 2 ^ w₁ ≤ a → X0.mem a = Y0.mem a) ∧
      (∀ a, 2 ^ w₂ ≤ a → X0.rmem a = Y0.rmem a) := by
  have p21 : 2 ^ w₂ ≤ 2 ^ w₁ := Nat.pow_le_pow_right (by norm_num) h21
  have p1w : 2 ^ w₁ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h1w
  have hA4 := hML.lay.hA; have hABb := hML.lay.hBb; have hCo := hML.lay.hCo
  have hBc := hML.lay.hBc; have hWB := hML.lay.hW; have hZB := hML.hZ; have hZ1 := hML.hW
  have pB1 : 2 ^ wB ≤ 2 ^ w₁ := Nat.pow_le_pow_right (by norm_num) hML.hle
  have hw1 : 1 < 2 ^ w := by omega
  -- (1) copy the ends to address 0
  obtain ⟨X1, c1, run1, cp1, fr1, -, rm1, -⟩ :=
    copyStage_run (w := w) (p := p) (N := 2 * m) (Q := ZE) (D := 0) hw1 (by omega) (by omega)
      (by omega) Y0
  -- (2) the MA registers
  obtain ⟨X2, c2, run2, mem2, regs2, rm2, -⟩ :=
    Section6Final.stage_setL (w := w) (p := p) (regsMA n m L) X1 hlMA
  -- (3) the MA ordering
  have hR2 : MAOrd.Regs (n := n) (m := m) L X2 := by
    simp [MAOrd.Regs, regs2, setRegs, regsMA]
  have hD2 : MAOrd.Data G X2 := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have hj := j.isLt
      have e1 := cp1 (2 * j) (by omega)
      have e2 := cp1 (2 * j + 1) (by omega)
      rw [mem2]
      have ee : (j : ℕ) + j = 2 * j := by ring
      rw [zero_add] at e1 e2
      refine ⟨by rw [e1, ← ee]; exact (hends j).1, by rw [e2, ← ee]; exact (hends j).2⟩
    · rw [rm2, rm1]; exact hcap j
  obtain ⟨X3, c3, run3, hI, fr3, rfr3⟩ := maStage (w := w) (p := p) G (h21.trans h1w) L hok X2 hR2 hD2
  have hD3 : MAOrd.Data G X3 := hI.2.2.2.1
  -- (4) copy the ends to `A`
  obtain ⟨X4, c4, run4, cp4, fr4, -, rm4, -⟩ :=
    copyStage_run (w := w) (p := p) (N := 2 * m) (Q := 0) (D := A) hw1 (by omega) (by omega)
      (by omega) X3
  -- (5) the Borůvka registers
  obtain ⟨X5, c5, run5, mem5, regs5, rm5, -⟩ :=
    Section6Final.stage_setL (w := w) (p := p) (regsB n m Bc Bb Co A Z) X4 hlB
  have r5 : ∀ r v, (r, v) ∈ regsB n m Bc Bb Co A Z → X5.regs r = v := by
    intro r v hrv
    simp [regs5, setRegs, regsB, Function.update_apply] at hrv ⊢
    rcases hrv with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> simp
  have hB5 : Base n m Bc Bb Co A X5 :=
    ⟨r5 20 n (by simp [regsB]), r5 21 m (by simp [regsB]), r5 22 Bc (by simp [regsB]),
      r5 23 Bb (by simp [regsB]), r5 24 Co (by simp [regsB]), r5 25 A (by simp [regsB])⟩
  have hin5 : ∀ j : Fin m, X5.mem (A + 2 * j) = (G.ends j).1 ∧
      X5.mem (A + 2 * j + 1) = (G.ends j).2 := by
    intro j
    have hj := j.isLt
    rw [mem5, cp4 (2 * j) (by omega), Nat.add_assoc, cp4 (2 * j + 1) (by omega), zero_add,
      zero_add]
    exact hD3.1 j
  have hR5 : ∀ j : Fin m, X5.rmem j = capR G j := by
    intro j; rw [rm5, rm4]; simp [capR, j.isLt]; exact hD3.2 j
  -- (6) the maximum spanning tree (ties broken by edge index)
  obtain ⟨T, hTR, X6, c6, run6, hflag, fr6, rm6⟩ := msfStage_tie (w := w) (p := p) G h1w hML hex
    X5 hB5 (r5 32 Z (by simp [regsB])) (r5 9 0 (by simp [regsB])) hin5 hR5
  have hT : G.IsMaxSTOn Finset.univ G.cap T := by rw [← W_capR G]; exact hTR
  -- composition
  have run := runS_seq_det run1 (runS_seq_det run2 (runS_seq_det run3 (runS_seq_det run4
    (runS_seq_det run5 run6))))
  obtain ⟨hinj, hlt, hMA, -, hlo⟩ := MAOrd.rinv_final G L hI
  refine ⟨T, hT, X6, _, run, ⟨MAOrd.ordOf L X3, hinj, hlt, hMA, fun hs e he => ?_⟩, fun e => ?_,
    hflag, fun a ha => ?_, fun a ha => ?_⟩
  · rw [rm6, rm5, rm4]; exact hlo hs e he
  · rw [rm6, rm5, rm4]; exact hD3.2 e
  · rw [fr6 a ha, mem5, fr4 a (Or.inr (by omega)), fr3 a (by omega), mem2,
      fr1 a (Or.inr (by omega))]
  · rw [rm6, rm5, rm4, rfr3 a ha, rm2, rm1]


end Prefix

section Main

open MeasureTheory Finset ExactMinCut.Section06
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Probability ExactMinCut.Section06.ScaleProg ExactMinCut.Section06.ScaleChain
open ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section04 ExactMinCut.Section05
open ExactMinCut.Section06.ScaleChainW ExactMinCut.Section06.Section6Final
open ExactMinCut.Section06.Section6Full (decB UofM UofM_pos)
open ExactMinCut.Section06.Section6Complete (firstRep TLay)
open Classical

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m))
variable {mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

/-- **Section 6 from the raw aggregated graph, ties allowed.** `Section6Raw2.sec6Raw2_law` without
the distinct-capacities hypothesis: given only that `G` has a spanning tree, there is a maximum
spanning tree `T` for the capacities (the one `msfB` computes, ties broken by edge index) for which
the program's output tree law is exactly that of `fullAlg` with the stored tree `T.image firstRep`
and the bracket `min_T c`. -/
theorem sec6Raw2_law_tie {C : CPar} {h WA : ℕ} (hh : 1 ≤ h) {wB w₁ w₂ : ℕ} (h21 : w₂ ≤ w₁)
    (h1w : w₁ ≤ w) (La : MAOrd.Lay) (hok : La.ok nv m w₂) {A Bc Bb Co : ℕ}
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hWL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    (hw : 2 ≤ w) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) (hV : 1 < Fintype.card (Fin nv)) (L : ℕ)
    (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (hGpos : ∀ e, 0 < G.cap e)
    (hex : ∃ T₁, G.IsSpanningTree T₁)
    {LO CP CU OUT P ZU A' TU PT Ev Q TR B RO WS PR CAP Z SN : ℕ} (a0 : Fin mo)
    (hML : BoruvkaMSF.MLay wB w₁ nv m Bc Bb Co A Z)
    (hlMA : ∀ x ∈ regsMA nv m La, x.2 < 2 ^ w) (hlB : ∀ x ∈ regsB nv m Bc Bb Co A Z, x.2 < 2 ^ w)
    {Y0 : State}
    -- the raw inputs
    (hends : ∀ e : Fin m, Y0.mem (C.ZE + (e + e)) = (G.ends e).1 ∧
      Y0.mem (C.ZE + (e + e) + 1) = (G.ends e).2)
    (hcap0 : ∀ e : Fin m, Y0.rmem e = G.cap e)
    (htab : BaseProgram.Tab PT m Y0.mem)
    (hpr : ∀ a : Fin mo, Y0.mem (PR + a) = pair a)
    (hcaps : ∀ k (h : k < mo), Y0.rmem (CAP + k) = c ⟨k, h⟩)
    (hone : Y0.rmem C.ONEA = 1)
    -- the raw data lies above the prefix's working areas
    (hZEh : 2 ^ w₁ ≤ C.ZE) (hZEw : C.ZE + 2 * m < 2 ^ w) (hPTh1 : 2 ^ w₁ ≤ PT)
    (hPRh1 : 2 ^ w₁ ≤ PR) (hCAPh2 : 2 ^ w₂ ≤ CAP) (hONEh : 2 ^ w₂ ≤ C.ONEA)
    -- the prefix's layout
    (hLH : Section6Raw.LH w m La.LB 0 C.LOB C.HIB LO CP PT Y0.mem)
    (hTL : TLay w mo m PR Z SN Q Y0.mem)
    (hZEsn : C.ZE + (m + m) ≤ SN ∨ SN + m ≤ C.ZE) (hZEq : C.ZE + (m + m) ≤ Q ∨ Q + mo ≤ C.ZE)
    (hPTsn : PT + m ≤ SN ∨ SN + m ≤ PT) (hPTq : PT + m ≤ Q ∨ Q + mo ≤ PT)
    (hWAlo : WA < LO ∨ LO + m ≤ WA) (hWAcp : WA < CP ∨ CP + m ≤ WA)
    (hWA1 : WA ≠ C.ONEA) (hWAcap : WA < CAP ∨ CAP + mo ≤ WA)
    (h1lo : C.ONEA < LO ∨ LO + m ≤ C.ONEA) (h1cp : C.ONEA < CP ∨ CP + m ≤ C.ONEA)
    (hCAPlo : CAP + mo ≤ C.LOB ∨ C.LOB + m ≤ CAP) (hCAPhi : CAP + mo ≤ C.HIB ∨ C.HIB + m ≤ CAP)
    (hCAPl : CAP + mo ≤ LO ∨ LO + m ≤ CAP) (hCAPc : CAP + mo ≤ CP ∨ CP + m ≤ CAP)
    -- the forest stage's layout
    (hLOh : 2 ^ w₀ ≤ LO) (hCPh : 2 ^ w₀ ≤ CP) (hPTh : C.TB + (C.T + 1) ≤ PT)
    (hPRh : C.TB + (C.T + 1) ≤ PR) (hCAPh : 2 ^ w₀ ≤ CAP) (hQh : C.TB + (C.T + 1) ≤ Q)
    (hZE : m + m ≤ C.ZE)
    (hb : CU + Fintype.card (Fin m) + 1 < 2 ^ w) (hLO : LO + Fintype.card (Fin m) ≤ CU)
    (hCP : CP + Fintype.card (Fin m) ≤ CU) (hVw : Fintype.card (Fin nv) < 2 ^ w)
    (hO : OUT + (Fintype.card (Fin nv) - 1) * L < 2 ^ w)
    (hLay : Section08.UnionFind.LayoutU w nv m L P ZU A' TU) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + (Fintype.card (Fin nv) - 1) * L ≤ Ev)
    (hET : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) ≤ TU)
    (hbE : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) + 2 < 2 ^ w)
    (hPRo : PR + mo ≤ OUT) (hQo : Q + mo ≤ OUT) (hCAPo : CAP + mo ≤ CU)
    (hQT : Q + mo ≤ TR) (hnw : nv < 2 ^ w)
    (hbA : A' + L * m + m + 1 < 2 ^ w) (hLw : L + 1 < 2 ^ w)
    (hLB : L ≤ 2 ^ B) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A' + L * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w) :
    ∃ T : Finset (Fin m), ∃ hTne : T.Nonempty, G.IsMaxSTOn univ G.cap T ∧
    ∃ ord : Fin nv → ℕ, ∃ hinj : Function.Injective ord, MAOrder G ord ∧
      ∃ S, WIn G ord C WA (T.inf' hTne G.cap) S ∧
      coins.map (outMap w p (.seq (pre0 nv m C.ZE A Bc Bb Co Z La)
          (preProg m La.LB 0 C.LOB C.HIB LO CP PT mo PR Z SN Q WA
            (oneProgW C m nv h WA LO CP CU OUT ((Fintype.card (Fin nv) - 1) * L) L P ZU A' TU PT Ev
              mo a0 Q TR B RO WS PR CAP))) Y0 (BaseTreeProgram.outTree mo TR)) =
        Section6Program.optLaw
          ((fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA S) (UofM (T.inf' hTne G.cap))
            (UofM_pos ((Finset.lt_inf'_iff _).2 fun e _ => hGpos e)) hc hsurj).map
            (treeAlg G L (T.image (firstRep pair hsurj)))) := by
  obtain ⟨T, hT, X0, c0, run, ⟨ord, hinj, -, hMA, hlo⟩, hcapX, hflag, frm, frr⟩ :=
    prefix_run_tie (w := w) (p := p) G h21 h1w La hok hML hZEh hZEw hlMA hlB hex Y0 hends hcap0
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hV
    have hs := hT.2.1.1 a b
    rw [h0] at hs
    exact hab ((BoruvkaMSF.joined_empty_iff (G := G) a b).2 hs)
  have p21 : 2 ^ w₂ ≤ 2 ^ w₁ := Nat.pow_le_pow_right (by norm_num) h21
  have hends0 : ∀ e : Fin m, X0.mem (C.ZE + (e + e)) = (G.ends e).1 ∧
      X0.mem (C.ZE + (e + e) + 1) = (G.ends e).2 := fun e => by
    rw [frm _ (by omega), frm _ (by omega)]; exact hends e
  have hlo0 : ∀ e : Fin m, X0.rmem (La.LB + e) = Section06.lo G ord e :=
    fun e => hlo hsimple e (hloop e)
  have hcap0' : ∀ e : Fin m, X0.rmem (0 + e) = G.cap e := fun e => by
    rw [zero_add]; exact hcapX e
  have htab' : BaseProgram.Tab PT m X0.mem := fun j hj => by
    rw [frm (PT + j) (by omega)]; exact htab j hj
  have hpr' : ∀ a : Fin mo, X0.mem (PR + a) = pair a := fun a => by
    rw [frm (PR + a) (by omega)]; exact hpr a
  have hcaps' : ∀ k (h : k < mo), X0.rmem (CAP + k) = c ⟨k, h⟩ := fun k hk => by
    rw [frr (CAP + k) (by omega)]; exact hcaps k hk
  have hone' : X0.rmem C.ONEA = 1 := by rw [frr _ hONEh]; exact hone
  have hLH' := lh_congr hLH (M' := X0.mem) (fun k _ => frm (PT + k) (by omega))
  have hTL' := tlay_congr hTL (M' := X0.mem) (fun a _ => frm (PR + a) (by omega))
  obtain ⟨S, hin, hlaw⟩ := sec6Final_law (p := p) G ord hh hC hWL hWA hw hinj hloop hsimple hV L
    hc hsurj hGpos hTne a0 hends0 hlo0 hcap0' hflag htab' hpr' hcaps' hone' hLH' hTL' hZEsn hZEq
    hPTsn hPTq hWAlo hWAcp hWA1 hWAcap h1lo h1cp hCAPlo hCAPhi hCAPl hCAPc hLOh hCPh hPTh hPRh
    hCAPh hQh hZE hb hLO hCP hVw hO hLay h2m hPO hOE hET hbE hPRo hQo hCAPo hQT hnw hbA hLw hLB
    hB1 hBw hWS hPR hCAP hA hRO hTR
  refine ⟨T, hTne, hT, ord, hinj, hMA, S, hin, ?_⟩
  rw [Section6Raw.prefix_law run]
  exact hlaw


end Main

end ExactMinCut.Section06.TieWeights

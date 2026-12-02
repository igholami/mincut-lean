import Mathlib
import ExactMinCut.Model.Programs.KKTNode24
import ExactMinCut.Model.Programs.KKTNode21
import ExactMinCut.Model.Programs.KKTNode22

/-!
# Compacted-list KKT, part 25: list order through the light filter

`lightNodeRTO_triple` is `KKTNode19.lightNodeRT_triple` with one more conclusion: the identifiers
of the light list are a **sublist** of the input's (the keep pass filters in order; the
empty-forest branch copies). The chain `lightFullFO` → `lightNodeFO_triple` →
`lightNodeRO_triple` → `lightNodeRTO_triple` repeats the proofs of `KKTNode12`/`KKTNode19`, using
`triple_and_pt` (two triples from one start state hold jointly: the machine is deterministic) to
add the exact keep-pass output of `keepList_triple` to `lightStage`. `KKTNode22.midO_T2` is
`mid_T2` with this order fact and the stream position.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

section Aux

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Two triples from one start state hold jointly (executions are deterministic). -/
theorem triple_and_pt {s : Stmt} {Q₁ Q₂ : Outcome → State → Prop} {B₁ B₂ : ℕ} (S0 : State)
    (h₁ : Triple w p ω (· = S0) s Q₁ B₁) (h₂ : Triple w p ω (· = S0) s Q₂ B₂) :
    Triple w p ω (· = S0) s (fun o st => Q₁ o st ∧ Q₂ o st) B₁ := by
  rintro st rfl
  obtain ⟨n₁, o₁, s₁, c₁, e₁, q₁, hc₁⟩ := h₁ st rfl
  obtain ⟨n₂, o₂, s₂, c₂, e₂, q₂, -⟩ := h₂ st rfl
  have e₁' := exec_mono (le_max_left n₁ n₂) e₁
  have e₂' := exec_mono (le_max_right n₁ n₂) e₂
  rw [e₁'] at e₂'
  simp only [Option.some.injEq, Prod.mk.injEq] at e₂'
  obtain ⟨rfl, rfl, rfl⟩ := e₂'
  exact ⟨n₁, o₁, s₁, c₁, e₁, ⟨q₁, q₂⟩, hc₁⟩

end Aux

/-- A filtered range is a sublist of the full `ofFn` list. -/
lemma fm_range_sublist {α : Type*} (f : ℕ → α) (P : ℕ → Prop) [DecidablePred P] :
    ∀ M, ((List.range M).filterMap fun j => if P j then some (f j) else none).Sublist
      (List.ofFn fun i : Fin M => f i)
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.filterMap_append, List.ofFn_succ', List.concat_eq_append]
    refine List.Sublist.append (fm_range_sublist f P M) ?_
    by_cases h : P M <;> simp [h]

section LightFullFO

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {wt : Fin m → ℝ}
  {Lb : Fin n → ℕ} {n' : ℕ}

/-- `lightFull_triple` with frames: word memory at addresses `≥ 2^{w₁}` outside the output region,
real memory at addresses `≥ 2^{w₁}`, and the stream position are unchanged. -/
theorem lightFullFO {w₀ w₁ L O M B0 Z Lg : ℕ} (S0 : State) (hn : 0 < n')
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (R : ℕ → ℝ)
    (hwt : ∀ j < M, ∀ h : (entry S0.mem L j).2.2 < m, R j = wt ⟨_, h⟩)
    (hinj : Function.Injective wt) (hLb : ∀ x, Lb x < n') {S : Finset (Fin m)} (hSY : S ⊆ Y)
    (hpos : 0 < (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card)
    (h01 : w₀ ≤ w₁) (h1 : w₁ ≤ w) (hLg : n' ≤ 2 ^ Lg) (hZL : 4 * n' + 2 * (Lg * n') ≤ Z)
    (hLgw : Lg < 2 ^ w₁)
    (hBm : 2 * (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card + 4 * n' ≤ B0)
    (hW0 : B0 + 3 * n' + 2 * (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card + 2 <
      2 ^ w₀)
    (hZ : 2 ^ w₀ ≤ Z)
    (hZw : Z + 3 * M + (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card + 3 * n' + 2 <
      2 ^ w₁)
    (hKIn : KKTV.KIn n' M (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card B0 Z
      (listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1))
      (forestG (listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1))
        (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)))
      (forestEmb (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)))
      (fun j => R j) S0)
    (h28 : S0.regs 28 = Lg) (h9 : S0.regs 9 < 2 ^ w₁)
    (hLhi : 2 ^ w₁ ≤ L) (hOhi : 2 ^ w₁ ≤ O)
    (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M)) :
    Triple w p ω (· = S0) (.seq KKTV.kktVerifyFast (keepList L (Z + 2 * M) 50 O M))
      (fun o st => o = .normal ∧
        RepL G B (KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y) Lb (listAt st.mem O (st.regs 57)) ∧
        (∀ x, 2 ^ w₁ ≤ x → (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        ((listAt st.mem O (st.regs 57)).map fun t => t.2.2).Sublist
          ((listAt S0.mem L M).map fun t => t.2.2))
      (809 * n' + 640 * (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card +
        127 * (Lg * n') + M * (240 * Lg + 250) + 200 + (M * (40 + 64) + 20) + 1) := by
  classical
  set hR' := repOfL hR wt R hwt with hR'd
  set F := KKTRec.msfOf G wt B S with hFd
  set A := forestIx hR' F with hAd
  set G' := listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1)
    with hG'
  have hFY : F ⊆ Y := (filter_subset _ _).trans hSY
  have hAF : G'.IsForest A := forestIx_forest hR' hLb hn hinj hSY
  have hGF := forestG_forest G' A hAF
  have h1' := fast_frame2 (p := p) (ω := ω) (G := G') (GF := forestG G' A) (ι := forestEmb A)
    (fun j : Fin M => R j) h01 h1 hn hpos hLg hZL hLgw hGF
    (fun _ => rfl) hBm hW0 hZ (by simpa using hZw) S0
  rw [image_forestEmb] at h1'
  refine triple_seq (M := fun st => (∀ i : Fin M, st.mem (Z + 2 * M + i) =
      Light.ind (i ∈ lightFor G' A univ fun j : Fin M => R j)) ∧
      (∀ x, 2 ^ w₁ ≤ x → st.mem x = S0.mem x) ∧ (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S0.rmem x) ∧
      st.pos = S0.pos)
    (triple_conseq h1' (fun st hst => ⟨hst, hst ▸ hKIn, hst ▸ h28, hst ▸ h9⟩)
      (fun o st ⟨ho, hfl, hfr, hrr, hps⟩ => ⟨ho, hfl, hfr, hrr, hps⟩) le_rfl) ?_
  intro S1 ⟨hfl, hfr, hrr, hps⟩
  have hent : ∀ j < M, entry S1.mem L j = entry S0.mem L j := fun j hj => by
    simp only [entry, ad]
    rw [hfr _ (by omega), hfr _ (by omega), hfr _ (by omega)]
  have hlist : listAt S1.mem L M = listAt S0.mem L M := by
    unfold listAt; congr 1; funext i; exact hent i i.2
  have hR1 : RepL G B Y Lb (listAt S1.mem L M) := hlist ▸ hR
  have hwt1 : ∀ j < M, ∀ h : (entry S1.mem L j).2.2 < m, R j = wt ⟨_, h⟩ := fun j hj h => by
    rw [hwt j hj (by rw [← hent j hj]; exact h)]
    congr 2; rw [hent j hj]
  have hG1 : listG n' M hn (fun j => (entry S1.mem L j).1) (fun j => (entry S1.mem L j).2.1) =
      G' := listG_congr hn (fun j hj => by rw [hent j hj]) (fun j hj => by rw [hent j hj])
  have hA1 : forestIx (repOfL hR1 wt R hwt1) F = A := by
    ext j
    simp only [forestIx, mem_filter, mem_univ, true_and, hAd]
    have := hent j j.2
    constructor
    · intro h; convert h using 2; simp [this]
    · intro h; convert h using 2; simp [this]
  have hflag : ∀ j (hj : j < M), S1.mem (Z + 2 * M + j) = Light.ind ((⟨j, hj⟩ : Fin M) ∈
      lightFor (listG n' M hn (fun j => (entry S1.mem L j).1) (fun j => (entry S1.mem L j).2.1))
        (forestIx (repOfL hR1 wt R hwt1) F) univ (fun j : Fin M => R j)) := fun j hj => by
    rw [hG1, hA1]; exact hfl ⟨j, hj⟩
  have hK : Z + 2 * M + M < 2 ^ w := by
    have : Z + 3 * M < 2 ^ w₁ := by omega
    have : 2 ^ w₁ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h1
    omega
  have hKO : Z + 2 * M + M ≤ O ∨ O + 3 * M ≤ Z + 2 * M := Or.inl (by omega)
  have key : ∀ j < M, keyOf S1.mem L 50 j = j := fun j _ => by simp [keyOf]
  have h01 : ∀ j < M, kbOf S1.mem L (Z + 2 * M) 50 j ≤ 1 := fun j hj => by
    simp only [kbOf, key j hj, hflag j hj, Light.ind]; split_ifs <;> omega
  have h2 := triple_and_pt S1
    (lightStage (p := p) (ω := ω) S1 hR1 R hwt1 hLb hn F hFY hflag hO hL dLO hK hKO)
    (keepList_triple (p := p) (ω := ω) S1 (Or.inl rfl) hO hL dLO
      (fun j hj => by rw [key j hj]; omega) (fun j hj => by rw [key j hj]; omega) h01)
  obtain ⟨N, o, st', c, he, ⟨⟨ho, hl, hF2, hR2, hP2⟩, -, hkl, -⟩, hc⟩ := h2 S1 rfl
  refine ⟨N, o, st', c, he, ⟨ho, hl, fun x hx hxo => ?_, fun x hx => ?_, ?_, ?_⟩, hc⟩
  rotate_right
  · rw [hkl, ← hlist]
    exact (fm_range_sublist _ _ M).map _
  · rw [hF2 x hxo, hfr x hx]
  · rw [hR2, hrr x hx]
  · rw [hP2, hps]

end LightFullFO

section LightNodeFO

open Classical

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {wt : Fin m → ℝ}
  {Lb : Fin n → ℕ}

/-- **The light-filter stage with frames.** `lightNode_triple` plus: word memory at addresses
`≥ 2^{w₁}` outside `[Oout, Oout + 3M)` and real memory at addresses `≥ 2^{w₁}` are unchanged, the
stream position is unchanged, register 200 is kept and register 201 ends at `M`. -/
theorem lightNodeFO_triple {L K O Z M n' RB B0 Oout w₀ w₁ : ℕ} (S0 : State) (hn : 0 < n')
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hinj : Function.Injective wt)
    (hLb : ∀ x, Lb x < n') {S : Finset (Fin m)} (hSY : S ⊆ Y)
    (hW : ∀ e : Fin m, S0.rmem (RB + e) = wt e)
    (hflagF : ∀ e : Fin m, S0.mem (K + e) = if e ∈ KKTRec.msfOf G wt B S then 1 else 0)
    (hZ : 2 * M ≤ Z) (hZO : Z + 4 * M ≤ O) (hOL : O + 3 * M ≤ L) (hOK : O + 3 * M ≤ K)
    (hKw : K + m < 2 ^ w) (hRB : n' + M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (hnw : 4 * n' + 4 < 2 ^ w) (hBw : Z + 5 * M + n' + B0 < 2 ^ w)
    (h01 : w₀ ≤ w₁) (h1 : w₁ ≤ w) (hZL : 4 * n' + 2 * (Nat.clog 2 n' * n') ≤ Z)
    (hLgw : Nat.clog 2 n' < 2 ^ w₁) (hBm : 2 * M + 4 * n' ≤ B0)
    (hW0 : B0 + 3 * n' + 2 * M + 2 < 2 ^ w₀) (hZ0 : 2 ^ w₀ ≤ Z)
    (hZw : Z + 4 * M + 3 * n' + 2 < 2 ^ w₁) (hLhi : 2 ^ w₁ ≤ L) (hOhi : 2 ^ w₁ ≤ Oout)
    (hOo : Oout + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) Oout (3 * M))
    (hO1 : O + 3 * M ≤ 2 ^ w₁) (h201 : S0.regs 201 = M) :
    Triple w p ω (· = S0) (lightNode L K O Z M n' RB B0 Oout)
      (fun o st => o = .normal ∧
        RepL G B (KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y) Lb
          (listAt st.mem Oout (st.regs 57)) ∧
        (∀ x, 2 ^ w₁ ≤ x → (x < Oout ∨ Oout + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        st.regs 200 = S0.regs 200 ∧ st.regs 201 = M ∧
        ((listAt st.mem Oout (st.regs 57)).map fun t => t.2.2).Sublist
          ((listAt S0.mem L M).map fun t => t.2.2))
      (lightCost n' M) := by
  set F := KKTRec.msfOf G wt B S with hFd
  set R : ℕ → ℝ := fun j => S0.rmem (RB + (entry S0.mem L j).2.2) with hRd
  have hwt0 : ∀ j < M, ∀ h : (entry S0.mem L j).2.2 < m, R j = wt ⟨_, h⟩ := fun j _ h => by
    simp only [hRd]; exact hW ⟨_, h⟩
  set A0 := forestIx (repOfL hR wt R hwt0) F with hA0
  have hcM : A0.card ≤ M := by simpa using A0.card_le_univ
  have hidlt : ∀ j < M, (entry S0.mem L j).2.2 < m := fun j hj =>
    hR.idlt _ (entry_mem_listAt hj)
  have hlab : ∀ j < M, (entry S0.mem L j).1 < n' ∧ (entry S0.mem L j).2.1 < n' := fun j hj => by
    obtain ⟨e1, e2⟩ := hR.ends _ (entry_mem_listAt hj) (hidlt j hj)
    exact ⟨e1 ▸ hLb _, e2 ▸ hLb _⟩
  have hflag : ∀ j < M, S0.mem (K + (entry S0.mem L j).2.2) = kbA A0 j := fun j hj => by
    have h := hflagF ⟨_, hidlt j hj⟩
    simp only at h
    rw [h]
    unfold kbA
    have hmem : (⟨j, hj⟩ : Fin M) ∈ A0 ↔ (⟨(entry S0.mem L j).2.2, hidlt j hj⟩ : Fin m) ∈ F := by
      simp [hA0, forestIx]
    by_cases hc : (⟨(entry S0.mem L j).2.2, hidlt j hj⟩ : Fin m) ∈ F
    · have hx : ∃ h : j < M, (⟨j, h⟩ : Fin M) ∈ A0 := ⟨hj, hmem.2 hc⟩
      simp only [hc, hx, ite_true]
    · have hx : ¬∃ h : j < M, (⟨j, h⟩ : Fin M) ∈ A0 := by
        rintro ⟨h', hh⟩; exact hc (hmem.1 hh)
      simp only [hc, hx, ite_false]
  have t1 := layout_triple (p := p) (ω := ω) (A := A0) S0 hn hlab hflag hZ hZO hOL
    (fun j _ => by omega) (fun j hj => by have := hidlt j hj; omega) hRB
    (fun j hj => by have := hidlt j hj; omega) hL hnw hBw
  have t1' := triple_addF2 S0 t1 (fun st => st.regs 200 = S0.regs 200 ∧ st.regs 201 = S0.regs 201)
    (fun N o st' c he => ⟨regs_frame 200 N _ _ _ _ _ he (layout_not_writes (le_refl _) _ _ _ _ _ _ _ _),
      regs_frame 201 N _ _ _ _ _ he (layout_not_writes (by norm_num) _ _ _ _ _ _ _ _)⟩)
  have hnM : n' + M ≤ 2 ^ w₁ := by omega
  set Bv := 809 * n' + 640 * M + 127 * (Nat.clog 2 n' * n') + M * (240 * Nat.clog 2 n' + 250) +
    200 + (M * (40 + 64) + 20) + 1 with hBv
  refine triple_cost_mono (triple_seq t1'
    (Boruvka.lift (B := 1 + Bv + 1) fun S1 hS1 => ?_)) ?_
  · obtain ⟨⟨hK1, h28, h9, hF1, hRm1, hP1⟩, h2001, h2011⟩ := hS1
    have hE : ∀ j, entry S1.mem L j = entry S0.mem L j := fun j => by
      simp only [entry, ad]
      rw [hF1 _ (by omega), hF1 _ (by omega), hF1 _ (by omega)]
    have hlist : listAt S1.mem L M = listAt S0.mem L M := by
      unfold listAt; congr 1; funext i; exact hE i
    have hR1 : RepL G B Y Lb (listAt S1.mem L M) := hlist ▸ hR
    have hwt1 : ∀ j < M, ∀ h : (entry S1.mem L j).2.2 < m, R j = wt ⟨_, h⟩ := fun j hj h => by
      have h' : (entry S0.mem L j).2.2 < m := hE j ▸ h
      rw [hwt0 j hj h']
      congr 2; rw [hE j]
    have hA : forestIx (repOfL hR1 wt R hwt1) F = A0 := by
      ext j; simp [hA0, forestIx, hE]
    have hG : listG n' M hn (fun j => (entry S1.mem L j).1) (fun j => (entry S1.mem L j).2.1) =
        listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) := by
      simp only [hE]
    have hK1' : KKTV.KIn n' M (forestIx (repOfL hR1 wt R hwt1) F).card B0 Z
        (listG n' M hn (fun j => (entry S1.mem L j).1) (fun j => (entry S1.mem L j).2.1))
        (forestG (listG n' M hn (fun j => (entry S1.mem L j).1)
          (fun j => (entry S1.mem L j).2.1)) (forestIx (repOfL hR1 wt R hwt1) F))
        (forestEmb (forestIx (repOfL hR1 wt R hwt1) F)) (fun j => R j) S1 := by
      rw [hG, hA]; exact hK1
    have hr1 : S1.regs 1 = A0.card := hK1.2.1
    -- the layout frames, read at addresses `≥ 2^{w₁}`
    have hmemL : ∀ x, 2 ^ w₁ ≤ x → S1.mem x = S0.mem x := fun x hx => hF1 x (by omega)
    have hrmL : ∀ x, 2 ^ w₁ ≤ x → S1.rmem x = S0.rmem x := fun x hx => hRm1 x (Or.inr (by omega))
    rcases Nat.eq_zero_or_pos A0.card with h0 | hpos
    · -- the empty forest: copy the list
      have he : (Expr.reg 1).eval w S1 = some 0 := by simp [Expr.eval, hr1, h0]
      have hFe : F = ∅ := msfOf_empty_of_ix hR wt R hwt0 hSY (Finset.card_eq_zero.1 h0)
      have hMw : M < 2 ^ w := by omega
      set S2 : State := { S1 with regs := Function.update S1.regs 201 M } with hS2
      have ta := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S1) (r := 201)
        (e := .const M) (v := M) (by simp [Expr.eval, hMw])
      have tc := copyList_triple (p := p) (ω := ω) (L := L) (O := Oout) (M := M) S2
        (by simp [hS2]) hOo hL dLO
      refine triple_cost_mono (CCLin.T_condF he (CCLin.T_seq ta (triple_conseq tc (fun _ h => h)
        (fun o st h => ?_) le_rfl))) ?_
      · obtain ⟨ho, h57, hl, hFc, hRc, hPc, h200c, h201c⟩ := h
        refine ⟨ho, ?_, fun x hx hxo => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
        rotate_left 6
        · rw [h57, hl, hS2, hlist]
        · rw [h57, hl, hS2, hlist, hFe]
          exact hR.light_empty wt
        · rw [hFc x hxo]; simp only [hS2]; exact hmemL x hx
        · rw [hRc]; simp only [hS2]; exact hrmL x hx
        · rw [hPc]; simp only [hS2]; exact hP1
        · rw [h200c]; simp [hS2, h2001]
        · rw [h201c]; simp [hS2]
      · simp only [Expr.size, hBv]
        generalize M * (240 * Nat.clog 2 n' + 250) = X
        generalize Nat.clog 2 n' * n' = Y
        omega
    · -- the forest is nonempty: the fast verifier and the keep pass
      have he : (Expr.reg 1).eval w S1 = some A0.card := by simp [Expr.eval, hr1]
      have hc1 : (forestIx (repOfL hR1 wt R hwt1) F).card = A0.card := by rw [hA]
      have tl := lightFullFO (p := p) (ω := ω) (L := L) (O := Oout) (M := M) (B0 := B0)
        (Z := Z) (Lg := Nat.clog 2 n') S1 hn hR1 R hwt1 hinj hLb hSY (by rw [hc1]; exact hpos)
        h01 h1 (Nat.le_pow_clog (by norm_num) n') hZL hLgw (by rw [hc1]; omega)
        (by rw [hc1]; omega) hZ0 (by rw [hc1]; omega) hK1' h28 (by rw [h9]; positivity) hLhi
        hOhi hOo hL dLO
      have tl' := triple_addF S1 tl (fun st => st.regs 200 = S1.regs 200 ∧
          st.regs 201 = S1.regs 201)
        (fun N o st' c he => by
          have hw : ∀ r, 200 ≤ r →
              ¬ (Stmt.seq KKTV.kktVerifyFast (keepList L (Z + 2 * M) 50 Oout M)).Writes r :=
            fun r hr hh => hh.elim (kkt_not_writes hr) (keep_not_writes hr _ _ _ _)
          exact ⟨regs_frame 200 N _ _ _ _ _ he (hw 200 le_rfl),
            regs_frame 201 N _ _ _ _ _ he (hw 201 (by norm_num))⟩)
      refine triple_cost_mono (CCLin.T_condT he (by omega) (triple_conseq tl' (fun _ h => h)
        (fun o st h => ?_) le_rfl)) ?_
      · obtain ⟨⟨ho, hl, hFm, hRr, hPp, hsub⟩, h200t, h201t⟩ := h
        refine ⟨ho, hl, fun x hx hxo => ?_, fun x hx => ?_, ?_, ?_, ?_, by rw [← hlist]; exact hsub⟩
        · rw [hFm x hx hxo, hmemL x hx]
        · rw [hRr x hx, hrmL x hx]
        · rw [hPp, hP1]
        · rw [h200t, h2001]
        · rw [h201t, h2011, h201]
      simp only [Expr.size, hBv]
      rw [hc1]
      generalize M * (240 * Nat.clog 2 n' + 250) = X
      generalize Nat.clog 2 n' * n' = Y
      omega
  · unfold lightCost
    simp only [hBv]
    ring_nf
    exact le_refl _

/-- **The light-filter stage with run-time sizes and frames.** From a state with `n'` in register
200 and `M` in register 201 (and the hypotheses of `lightNode_triple`), `lightNodeR` writes the
light child at `Oout`; word memory at addresses `≥ 2^{w₁}` outside `[Oout, Oout + 3M)` and real
memory at addresses `≥ 2^{w₁}` are unchanged, the stream position is unchanged, and registers 200,
201 still hold `n'`, `M`. -/
theorem lightNodeRO_triple {L K O Z M n' RB B0 Oout w₀ w₁ : ℕ} (S0 : State) (hn : 0 < n')
    (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hinj : Function.Injective wt)
    (hLb : ∀ x, Lb x < n') {S : Finset (Fin m)} (hSY : S ⊆ Y)
    (hW : ∀ e : Fin m, S0.rmem (RB + e) = wt e)
    (hflagF : ∀ e : Fin m, S0.mem (K + e) = if e ∈ KKTRec.msfOf G wt B S then 1 else 0)
    (hZ : 2 * M ≤ Z) (hZO : Z + 4 * M ≤ O) (hOL : O + 3 * M ≤ L) (hOK : O + 3 * M ≤ K)
    (hKw : K + m < 2 ^ w) (hRB : n' + M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (hnw : 4 * n' + 4 < 2 ^ w) (hBw : Z + 5 * M + n' + B0 < 2 ^ w)
    (h01 : w₀ ≤ w₁) (h1 : w₁ ≤ w) (hZL : 4 * n' + 2 * (Nat.clog 2 n' * n') ≤ Z)
    (hLgw : Nat.clog 2 n' < 2 ^ w₁) (hBm : 2 * M + 4 * n' ≤ B0)
    (hW0 : B0 + 3 * n' + 2 * M + 2 < 2 ^ w₀) (hZ0 : 2 ^ w₀ ≤ Z)
    (hZw : Z + 4 * M + 3 * n' + 2 < 2 ^ w₁) (hLhi : 2 ^ w₁ ≤ L) (hOhi : 2 ^ w₁ ≤ Oout)
    (hOo : Oout + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) Oout (3 * M))
    (hO1 : O + 3 * M ≤ 2 ^ w₁) :
    Triple w p ω (· = S0) (lightNodeR L K O Z RB B0 Oout)
      (fun o st => o = .normal ∧
        RepL G B (KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y) Lb
          (listAt st.mem Oout (st.regs 57)) ∧
        (∀ x, 2 ^ w₁ ≤ x → (x < Oout ∨ Oout + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        st.regs 200 = n' ∧ st.regs 201 = M ∧
        ((listAt st.mem Oout (st.regs 57)).map fun t => t.2.2).Sublist
          ((listAt S0.mem L M).map fun t => t.2.2))
      (lightCost n' M + 21) := by
  have hb : Z + 3 * M < 2 ^ w := by omega
  have hnw' : n' < 2 ^ w := by omega
  set S1 := loadSt S0 n' M Z with hS1
  have t0 := loadR_triple (p := p) (ω := ω) S0 h200 h201 hb
  have hm : S1.mem = S0.mem := rfl
  have hrm : S1.rmem = S0.rmem := rfl
  have hps : S1.pos = S0.pos := rfl
  have h2011 : S1.regs 201 = M := by simp [hS1, loadSt, h201]
  have h2001 : S1.regs 200 = n' := by simp [hS1, loadSt, h200]
  have tF := lightNodeFO_triple (p := p) (ω := ω) (L := L) (K := K) (O := O) (Z := Z) (M := M)
    (n' := n') (RB := RB) (B0 := B0) (Oout := Oout) (w₀ := w₀) (w₁ := w₁) S1 hn
    (by rw [hm]; exact hR) hinj hLb hSY (by rw [hrm]; exact hW) (by rw [hm]; exact hflagF)
    hZ hZO hOL hOK hKw hRB hRBw hL hnw hBw h01 h1 hZL hLgw hBm hW0 hZ0 hZw hLhi hOhi hOo dLO hO1
    h2011
  have tB := triple_of_sag (lightNode_sag L K O Z M n' RB B0 Oout)
    (lightNode_noWr L K O Z M n' RB B0 Oout) (fun st hst => hst ▸ loadSt_tinv hnw' hb) tF
  refine triple_cost_mono (triple_seq t0 (triple_conseq tB (fun st h => h) (fun o st h => ?_)
    le_rfl)) (by omega)
  obtain ⟨ho, hl, hFm, hRr, hPp, h200t, h201t, hsub⟩ := h
  exact ⟨ho, hl, fun x hx hxo => (hFm x hx hxo).trans (by rw [hm]),
    fun x hx => (hRr x hx).trans (by rw [hrm]), hPp.trans hps, h200t.trans h2001, h201t,
    by rw [hm] at hsub; exact hsub⟩

end LightNodeFO

end

end ExactMinCut.Model.Programs.KKTNode

namespace ExactMinCut.Model.Programs.KKTNode19

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTNode (RepL listAt lightNodeR lightCost ListLT)
open ExactMinCut.Model.Programs.KKTMachine (Disj)
open Classical

noncomputable section

section LightTO

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {wt : Fin m → ℝ}
  {Lb : Fin n → ℕ}

/-- **The light filter with only the listed-label bound.** As `lightNodeR_triple`, with
`ListLT l n'` in place of `∀ x, Lb x < n'`; the output again has labels `< n'`. -/
theorem lightNodeRTO_triple {L K O Z M n' RB B0 Oout w₀ w₁ : ℕ} (S0 : State) (hn : 0 < n')
    (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLt : ListLT (listAt S0.mem L M) n')
    (hinj : Function.Injective wt) {S : Finset (Fin m)} (hSY : S ⊆ Y)
    (hW : ∀ e : Fin m, S0.rmem (RB + e) = wt e)
    (hflagF : ∀ e : Fin m, S0.mem (K + e) = if e ∈ KKTRec.msfOf G wt B S then 1 else 0)
    (hZ : 2 * M ≤ Z) (hZO : Z + 4 * M ≤ O) (hOL : O + 3 * M ≤ L) (hOK : O + 3 * M ≤ K)
    (hKw : K + m < 2 ^ w) (hRB : n' + M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (hnw : 4 * n' + 4 < 2 ^ w) (hBw : Z + 5 * M + n' + B0 < 2 ^ w)
    (h01 : w₀ ≤ w₁) (h1 : w₁ ≤ w) (hZL : 4 * n' + 2 * (Nat.clog 2 n' * n') ≤ Z)
    (hLgw : Nat.clog 2 n' < 2 ^ w₁) (hBm : 2 * M + 4 * n' ≤ B0)
    (hW0 : B0 + 3 * n' + 2 * M + 2 < 2 ^ w₀) (hZ0 : 2 ^ w₀ ≤ Z)
    (hZw : Z + 4 * M + 3 * n' + 2 < 2 ^ w₁) (hLhi : 2 ^ w₁ ≤ L) (hOhi : 2 ^ w₁ ≤ Oout)
    (hOo : Oout + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) Oout (3 * M))
    (hO1 : O + 3 * M ≤ 2 ^ w₁) :
    Triple w p ω (· = S0) (lightNodeR L K O Z RB B0 Oout)
      (fun o st => o = .normal ∧
        RepL G B (KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y) Lb
          (listAt st.mem Oout (st.regs 57)) ∧
        ListLT (listAt st.mem Oout (st.regs 57)) n' ∧
        (∀ x, 2 ^ w₁ ≤ x → (x < Oout ∨ Oout + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        st.regs 200 = n' ∧ st.regs 201 = M ∧
        ((listAt st.mem Oout (st.regs 57)).map fun t => t.2.2).Sublist
          ((listAt S0.mem L M).map fun t => t.2.2))
      (lightCost n' M + 21) := by
  set l := listAt S0.mem L M with hl
  set G' := bridgeG G n' hn Lb l with hG'
  have hR' : RepL G' ∅ Y (fun x => x.val) l := RepL.toBridge hR hLt
  have hmsf : KKTRec.msfOf G' wt ∅ S = KKTRec.msfOf G wt B S := msfOf_bridge hR hLt hSY
  have hflag' : ∀ e : Fin m, S0.mem (K + e) = if e ∈ KKTRec.msfOf G' wt ∅ S then 1 else 0 := by
    intro e; rw [hmsf]; exact hflagF e
  have t := KKTNode.lightNodeRO_triple (p := p) (ω := ω) (G := G') (B := ∅) (Y := Y) (wt := wt)
    (Lb := fun x => x.val) (L := L) (K := K) (O := O) (Z := Z) (M := M) (n' := n') (RB := RB)
    (B0 := B0) (Oout := Oout) (w₀ := w₀) (w₁ := w₁) S0 hn h200 h201 hR' hinj (fun x => x.2)
    hSY hW hflag' hZ hZO hOL hOK hKw hRB hRBw hL hnw hBw h01 h1 hZL hLgw hBm hW0 hZ0 hZw hLhi
    hOhi hOo dLO hO1
  refine triple_conseq t (fun _ h => h) (fun o st h => ?_) le_rfl
  obtain ⟨ho, hrep, hfr, hrfr, hpos, h200', h201', hsub⟩ := h
  have hFY : KKTRec.msfOf G wt B S ⊆ Y := (KKTRec.msfOf_subset _ _).trans hSY
  rw [hmsf, lightB_bridge hR hLt hFY] at hrep
  have hLY : KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y ⊆ Y := by
    intro e he; unfold KKTRec.lightB at he; exact (mem_filter.1 he).1
  obtain ⟨hrepG, hltG⟩ := RepL.ofBridge hR hLt hLY hrep
  exact ⟨ho, hrepG, hltG, hfr, hrfr, hpos, h200', h201', hsub⟩


end LightTO

end

end ExactMinCut.Model.Programs.KKTNode19

namespace ExactMinCut.Model.Programs.KKTNode22

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTNode20 ExactMinCut.Model.Programs.KKTNode21
open ExactMinCut.Model.Programs.KKTNode (RepL listAt entry ad ListLT)

noncomputable section

section MidO

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar2}

/-- **`mid_T2` with the order and the stream position**: additionally, the light list's
identifiers are a sublist of the child list's, the stream position is unchanged, and so is word
memory in `[K + m, Lst (ℓ + 1))`. -/
theorem midO_T2 (hk : KOK2 w n m k) {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ}
    (hw : Function.Injective wt) (ω : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ < k.D)
    {B₁ Y₁ S B' : Finset (Fin m)} (hSY : S ⊆ Y₁) (S1 : State) (hsel : Sel2 k ℓ B' S1)
    (hkid : Kid2 G wt k ℓ B₁ Y₁ S1) (hout : Out2 k (ℓ + 1) (KKTRec.msfOf G wt B₁ S) S1) :
    Triple w p ω (· = S1) (midS2 m k ℓ)
      (fun o st => o = .normal ∧ Sel2 k ℓ B' st ∧
        In2 G wt k (ℓ + 1) B₁ (KKTRec.lightB G wt B₁ (KKTRec.msfOf G wt B₁ S) Y₁) st ∧
        Fr2 m k ℓ S1 st ∧ st.pos = S1.pos ∧
        (∀ x, k.K + m ≤ x → x < bs2 k.H m ℓ + 16 * m + 4 → st.mem x = S1.mem x) ∧
        ((listAt st.mem (Lst k.H m (ℓ + 1)) (st.mem (LEN k.H m (ℓ + 1)))).map fun t => t.2.2).Sublist
          ((listAt S1.mem (CH k.H m ℓ) (S1.mem (CLEN k.H m ℓ))).map fun t => t.2.2))
      (cmidF (S1.mem (NC k.H m ℓ)) (S1.mem (CLEN k.H m ℓ))) := by
  obtain ⟨⟨Lb, hR, hLT⟩, hn'0, hn'n, hG, hrk⟩ := hkid
  set F := KKTRec.msfOf G wt B₁ S with hFdef
  have htop := top_lvl2 hk (le_of_lt hℓ)
  have hHb : k.H ≤ bs2 k.H m ℓ := H_le_bs2 _ _ _
  simp only [Sel2, Out2, midS2, Lst, LEN, NC, CH, CLEN, SL, SLEN,
    bs2_succ] at hsel hout hR hLT hn'0 hn'n htop ⊢
  set b := bs2 k.H m ℓ with hb
  set n' := S1.mem (b + 7 * m + 1) with hn'
  set M := S1.mem (b + 10 * m + 2) with hMdef
  set cF := S1.mem (b + 16 * m + 4 + 16 * m + 3) with hcF
  set Lc := KKTNode.lightCost n' M with hLc
  unfold Sz2 at htop
  have hm1 := m_lt_w1' hk
  have hw1 := w1_le_w' hk
  have hK1 := hk.w1K
  have hKMP := hk.KMP
  have hMPH := hk.MPH
  have hw2 := hk.hw2
  have hMm : M ≤ m := by have := KKTNode13.RepL.length_le_m hR; rwa [listAt_len] at this
  have hcFM : cF ≤ M := by
    have := IdList.length_le_of hout (fun e he => msfOf_sub_listed hR hSY he)
    rwa [listAt_len, listAt_len] at this
  have hids : ∀ t ∈ listAt S1.mem (b + 16 * m + 4 + 10 * m + 3) cF, t.2.2 < m := hout.2.1
  have hnw : n < 2 ^ w := by have := hk.nw; omega
  -- step 1: `r250 := SLEN(ℓ+1)`
  have t1 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S1) (r := 250)
    (e := .load (.const (b + 16 * m + 4 + 16 * m + 3))) (v := cF) (by simp [Expr.eval]; omega)
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := 88 * M + Lc + 55)
    fun S2 hS2 => ?_)) (by unfold cmidF; simp only [Expr.size]; omega)
  have h2mem : S2.mem = S1.mem := by rw [hS2]
  have h2r : S2.rmem = S1.rmem := by rw [hS2]
  have h2250 : S2.regs 250 = cF := by rw [hS2]; simp
  have h2pos : S2.pos = S1.pos := by rw [hS2]
  -- step 2: set the forest flags
  have t2 := KKTNode16.flagProg_triple (w := w) (p := p) (ω := ω)
    (L := b + 16 * m + 4 + 10 * m + 3) (F := k.K) (v := 1) (rc := 250) (c := cF) S2
    (by norm_num) h2250 (by omega) (by omega)
    (fun i hi => by rw [h2mem]; have := hids _ (KKTNode.entry_mem_listAt hi); omega)
    (fun i hi => Or.inl (by rw [h2mem]; have := hids _ (KKTNode.entry_mem_listAt hi); omega))
  refine triple_cost_mono (triple_seq t2 (Boruvka.lift (B := 44 * M + Lc + 46)
    fun S3 hS3 => ?_)) (by omega)
  obtain ⟨h3mem, h3r, h3pos, h3regs⟩ := hS3
  have hK3 : ∀ e : Fin m, S3.mem (k.K + e) = if e ∈ F then 1 else 0 := fun e => by
    rw [h3mem, h2mem, setMem_flags hout]
    split_ifs
    · rfl
    · exact hG.2.1 e e.2
  have hA3 : ∀ x, (x < k.K ∨ k.K + m ≤ x) → S3.mem x = S1.mem x := fun x hx => by
    rw [h3mem, h2mem]; exact setMem_away hids _ _ _ _ hx
  -- step 3: `r200 := NC`
  have e3 : S3.mem (b + 7 * m + 1) = n' := hA3 _ (Or.inr (by omega))
  have t3 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S3) (r := 200)
    (e := .load (.const (b + 7 * m + 1))) (v := n') (by simp [Expr.eval, e3]; omega)
  refine triple_cost_mono (triple_seq t3 (Boruvka.lift (B := 44 * M + Lc + 42)
    fun S4 hS4 => ?_)) (by simp only [Expr.size]; omega)
  have h4mem : S4.mem = S3.mem := by rw [hS4]
  have h4r : S4.rmem = S3.rmem := by rw [hS4]
  have h4200 : S4.regs 200 = n' := by rw [hS4]; simp
  have h4pos : S4.pos = S3.pos := by rw [hS4]
  -- step 4: `r201 := CLEN`
  have e4 : S4.mem (b + 10 * m + 2) = M := by rw [h4mem]; exact hA3 _ (Or.inr (by omega))
  have t4 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S4) (r := 201)
    (e := .load (.const (b + 10 * m + 2))) (v := M) (by simp [Expr.eval, e4]; omega)
  refine triple_cost_mono (triple_seq t4 (Boruvka.lift (B := 44 * M + Lc + 38)
    fun S5 hS5 => ?_)) (by simp only [Expr.size]; omega)
  have h5mem : S5.mem = S3.mem := by rw [hS5, h4mem]
  have h5r : S5.rmem = S1.rmem := by rw [hS5, h4r, h3r, h2r]
  have h5200 : S5.regs 200 = n' := by rw [hS5]; simp [h4200]
  have h5201 : S5.regs 201 = M := by rw [hS5]; simp
  have h5pos : S5.pos = S4.pos := by rw [hS5]
  -- step 5: the light filter
  have hR5 : RepL G B₁ Y₁ Lb (listAt S5.mem (b + 7 * m + 2) M) := by
    rw [h5mem, listAt_eq_of (m2 := S1.mem) (fun x hx _ => hA3 x (Or.inr (by omega)))]
    exact hR
  have hLt5 : ListLT (listAt S5.mem (b + 7 * m + 2) M) n' := by
    rw [h5mem, listAt_eq_of (m2 := S1.mem) (fun x hx _ => hA3 x (Or.inr (by omega)))]
    exact hLT
  have hW5 : ∀ e : Fin m, S5.rmem (k.RB + e) = wt e := fun e => by rw [h5r]; exact hG.1 e
  have hfl5 : ∀ e : Fin m, S5.mem (k.K + e) = if e ∈ F then 1 else 0 := fun e => by
    rw [h5mem]; exact hK3 e
  have hcl : Nat.clog 2 n' ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hn'n
  have hcl2 := Nat.mul_le_mul hcl hn'n
  have := hk.Zm
  have := hk.Z0
  have := hk.ZL
  have := hk.Z1
  have := hk.Lg
  have := hk.nw
  have := hk.Bw
  have := hk.B0m
  have := hk.B0w
  have := hk.RBm
  have := hk.RBw
  have t5 := KKTNode19.lightNodeRTO_triple (w := w) (p := p) (ω := ω) (G := G) (B := B₁)
    (Y := Y₁) (wt := wt) (Lb := Lb) (L := b + 7 * m + 2) (K := k.K) (O := k.Z + 4 * m)
    (Z := k.Z) (M := M) (n' := n') (RB := k.RB) (B0 := k.B0) (Oout := b + 16 * m + 4)
    (w₀ := k.w₀) (w₁ := k.w₁) S5 hn'0 h5200 h5201 hR5 hLt5 hw hSY hW5 hfl5 (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hk.w01 hk.w1w (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
  refine triple_cost_mono (triple_seq t5 (Boruvka.lift (B := 44 * M + 16)
    fun S6 hS6 => ?_)) (by omega)
  obtain ⟨hrep6, hlt6, hfr6, hr6, hpos6, -, -, hsub6⟩ := hS6
  have hM₂ : S6.regs 57 ≤ m := by
    have := KKTNode13.RepL.length_le_m hrep6; rwa [listAt_len] at this
  set M₂ := S6.regs 57 with hM₂def
  -- step 6: store the light list's length
  have t6 := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S6)
    (a := .const (b + 16 * m + 4 + 3 * m)) (e := .reg 57) (x := b + 16 * m + 4 + 3 * m)
    (v := M₂) (by simp [Expr.eval]; omega) (by simp [Expr.eval, hM₂def])
  refine triple_cost_mono (triple_seq t6 (Boruvka.lift (B := 44 * M + 12)
    fun S7 hS7 => ?_)) (by simp only [Expr.size]; omega)
  have h7mem : S7.mem = Function.update S6.mem (b + 16 * m + 4 + 3 * m) M₂ := by rw [hS7]
  have h7r : S7.rmem = S6.rmem := by rw [hS7]
  have h7pos : S7.pos = S6.pos := by rw [hS7]
  -- memory of `S7` above the flags
  have m71 : ∀ x, k.K + m ≤ x → (x < b + 16 * m + 4 ∨ b + 16 * m + 4 + 3 * m < x) →
      S7.mem x = S1.mem x := fun x h1 h2 => by
    rw [h7mem, Function.update_of_ne (by omega), hfr6 x (by omega) (by omega), h5mem]
    exact hA3 x (Or.inr h1)
  -- step 7: `r250 := SLEN(ℓ+1)`
  have e7 : S7.mem (b + 16 * m + 4 + 16 * m + 3) = cF := m71 _ (by omega) (Or.inr (by omega))
  have t7 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S7) (r := 250)
    (e := .load (.const (b + 16 * m + 4 + 16 * m + 3))) (v := cF) (by simp [Expr.eval, e7]; omega)
  refine triple_cost_mono (triple_seq t7 (Boruvka.lift (B := 44 * M + 8)
    fun S8 hS8 => ?_)) (by simp only [Expr.size]; omega)
  have h8mem : S8.mem = S7.mem := by rw [hS8]
  have h8r : S8.rmem = S7.rmem := by rw [hS8]
  have h8pos : S8.pos = S7.pos := by rw [hS8]
  have h8250 : S8.regs 250 = cF := by rw [hS8]; simp
  have hL8 : listAt S8.mem (b + 16 * m + 4 + 10 * m + 3) cF =
      listAt S1.mem (b + 16 * m + 4 + 10 * m + 3) cF := by
    rw [h8mem]; exact listAt_eq_of fun x hx1 hx2 => m71 x (by omega) (Or.inr (by omega))
  have hids8 : ∀ i < cF, (entry S8.mem (b + 16 * m + 4 + 10 * m + 3) i).2.2 < m :=
    fun i hi => hids _ (by rw [← hL8]; exact KKTNode.entry_mem_listAt hi)
  -- step 8: clear the forest flags
  have t8 := KKTNode16.flagProg_triple (w := w) (p := p) (ω := ω)
    (L := b + 16 * m + 4 + 10 * m + 3) (F := k.K) (v := 0) (rc := 250) (c := cF) S8
    (by norm_num) h8250 (by omega) (by omega)
    (fun i hi => by have := hids8 i hi; omega)
    (fun i hi => Or.inl (by have := hids8 i hi; omega))
  refine triple_conseq t8 (fun _ h => h) (fun o st hst => ?_) (by omega)
  obtain ⟨ho, hmF, hrF, hpF, -⟩ := hst
  rw [hL8] at hmF
  have hlowF : ∀ x, k.K + m ≤ x → (x < b + 16 * m + 4 ∨ b + 16 * m + 4 + 3 * m < x) →
      st.mem x = S1.mem x := fun x h1 h2 => by
    rw [hmF, setMem_away hids _ _ _ _ (Or.inr h1), h8mem]; exact m71 x h1 h2
  have hKF : ∀ j < m, st.mem (k.K + j) = 0 := fun j hj => by
    have e := setMem_flags hout S8.mem k.K 0 ⟨j, hj⟩
    simp only at e
    rw [hmF, e]
    split_ifs with hjF
    · rfl
    · rw [h8mem, h7mem, Function.update_of_ne (by omega), hfr6 _ (by omega) (by omega),
        show S5.mem (k.K + j) = if (⟨j, hj⟩ : Fin m) ∈ F then 1 else 0 from hfl5 ⟨j, hj⟩]
      simp [hjF]
  have hrF' : ∀ x, 2 ^ k.w₁ ≤ x → st.rmem x = S1.rmem x := fun x hx => by
    rw [hrF, h8r, h7r, hr6 x hx, h5r]
  have hfrF : Fr2 m k ℓ S1 st := by
    refine ⟨fun x hx1 hx2 => ?_, hrF'⟩
    by_cases hx : x < k.K + m
    · obtain ⟨j, rfl⟩ : ∃ j, x = k.K + j := ⟨x - k.K, by omega⟩
      rw [hKF j (by omega), hG.2.1 j (by omega)]
    · exact hlowF x (by omega) (Or.inl (by omega))
  refine ⟨ho, ?_, ⟨⟨Lb, ?_, ?_⟩, glob_of_fr hk hfrF hG, ?_⟩, hfrF,
    by rw [hpF, h8pos, h7pos, hpos6, h5pos, h4pos, h3pos, h2pos],
    fun x h1 h2 => hlowF x h1 (Or.inl h2), ?_⟩
  · -- the selected list of level `ℓ` is untouched
    have hlen := hsel.length_le
    rw [listAt_len] at hlen
    rw [hlowF _ (by omega) (Or.inl (by omega)), listAt_eq_of (m2 := S1.mem)
      (fun x hx1 hx2 => hlowF x (by omega) (Or.inl (by omega)))]
    exact hsel
  · simp only [Lst, LEN, bs2_succ]
    have eL : st.mem (b + 16 * m + 4 + 3 * m) = M₂ := by
      rw [hmF, setMem_away hids _ _ _ _ (Or.inr (by omega)), h8mem, h7mem, Function.update_self]
    rw [eL, listAt_eq_of (m2 := S6.mem) (fun x hx1 hx2 => by
      rw [hmF, setMem_away hids _ _ _ _ (Or.inr (by omega)), h8mem, h7mem,
        Function.update_of_ne (by omega)])]
    exact hrep6
  · simp only [Lst, LEN, bs2_succ]
    have eL : st.mem (b + 16 * m + 4 + 3 * m) = M₂ := by
      rw [hmF, setMem_away hids _ _ _ _ (Or.inr (by omega)), h8mem, h7mem, Function.update_self]
    rw [eL, listAt_eq_of (m2 := S6.mem) (fun x hx1 hx2 => by
      rw [hmF, setMem_away hids _ _ _ _ (Or.inr (by omega)), h8mem, h7mem,
        Function.update_of_ne (by omega)])]
    exact fun t ht => ⟨lt_of_lt_of_le (hlt6 t ht).1 hn'n, lt_of_lt_of_le (hlt6 t ht).2 hn'n⟩
  · have hsub : KKTRec.lightB G wt B₁ F Y₁ ⊆ Y₁ := lightB_sub
    have := KKTCost.rk_anti (G := G) (B := B₁) hsub
    have h4 : (0 : ℝ) ≤ 4 ^ (ℓ + 1) := by positivity
    exact (mul_le_mul_of_nonneg_right this h4).trans hrk
  · have eL : st.mem (b + 16 * m + 4 + 3 * m) = M₂ := by
      rw [hmF, setMem_away hids _ _ _ _ (Or.inr (by omega)), h8mem, h7mem, Function.update_self]
    rw [eL, listAt_eq_of (m2 := S6.mem) (fun x hx1 hx2 => by
      rw [hmF, setMem_away hids _ _ _ _ (Or.inr (by omega)), h8mem, h7mem,
        Function.update_of_ne (by omega)])]
    rw [h5mem, listAt_eq_of (m2 := S1.mem) (fun x hx _ => hA3 x (Or.inr (by omega)))] at hsub6
    exact hsub6

end MidO

end

end ExactMinCut.Model.Programs.KKTNode22

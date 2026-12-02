import Mathlib
import ExactMinCut.Model.Programs.KKTNode13
import ExactMinCut.Model.Programs.KKTNode4b
import ExactMinCut.Model.Programs.KKTNode16

/-!
# Compacted-list KKT, part 19: the light filter at the node's own label bound

`KKTNode12.lightNodeR_triple` asks for a ghost labelling bounded on **every** vertex
(`∀ x, Lb x < n'`). After the 0-based renumbering of `KKTRenum0` only the *listed* labels are
bounded by the node's label count `c`; components the list never touches keep larger ghost labels.
This file removes that obstacle without touching the light-filter proofs, by moving the node to
its **list graph** `bridgeG`:

* `bridgeG G n' hn Lb l`: vertices `Fin n'` (the labels), edges `Fin m` (the original
  identifiers); a listed edge joins its two labels, every other edge is a loop at `0`.
* `bridge_joined`: for `F ⊆ Y` and vertices with labels `< n'`, connectivity in `G` through
  `B ∪ F` equals connectivity in the list graph through `F`.
* `msfOf_bridge`, `lightB_bridge`: the forest and the light set of the node are the same in both
  graphs (`B` becomes `∅`).
* `RepL.toBridge` / `RepL.ofBridge`: a list representing `(B, Y)` in `G` with listed labels `< n'`
  represents `(∅, Y)` in the list graph under the identity labelling (bounded on every vertex),
  and back.

Applying the existing `lightNodeR_triple` to the list graph gives **`lightNodeRT_triple`**: the
light filter with only the listed-label bound `ListLT l n'`, producing a list representing
`(B, lightB B (msfOf B S) Y)` in `G` whose labels are again `< n'`, at cost `lightCost n' M + 21`.
-/

namespace ExactMinCut.Model.Programs.KKTNode19

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTNode (RepL listAt lightNodeR lightCost)
open ExactMinCut.Model.Programs.KKTMachine (Disj)
open Classical

noncomputable section

section Bridge

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- An identifier is listed. -/
def Listed (l : List (ℕ × ℕ × ℕ)) (e : Fin m) : Prop := ∃ t ∈ l, t.2.2 = e.val

/-- **The list graph**: listed edges join their labels, the others are loops at `0`. -/
def bridgeG (n' : ℕ) (hn : 0 < n') (Lb : Fin n → ℕ) (l : List (ℕ × ℕ × ℕ)) :
    Multigraph (Fin n') (Fin m) where
  ends e := if Listed l e then
      (⟨Lb (G.ends e).1 % n', Nat.mod_lt _ hn⟩, ⟨Lb (G.ends e).2 % n', Nat.mod_lt _ hn⟩)
    else (⟨0, hn⟩, ⟨0, hn⟩)
  cap _ := 0
  cap_nonneg _ := le_rfl

/-- The list-graph vertex of a vertex. -/
def vtx (n' : ℕ) (hn : 0 < n') (Lb : Fin n → ℕ) (x : Fin n) : Fin n' :=
  ⟨Lb x % n', Nat.mod_lt _ hn⟩

variable {G} {n' : ℕ} {hn : 0 < n'} {B Y : Finset (Fin m)} {Lb : Fin n → ℕ}
  {l : List (ℕ × ℕ × ℕ)}

lemma listed_lt (hR : RepL G B Y Lb l) (hLt : KKTNode.ListLT l n') {e : Fin m}
    (he : Listed l e) : Lb (G.ends e).1 < n' ∧ Lb (G.ends e).2 < n' := by
  obtain ⟨t, ht, hte⟩ := he
  have hid : (⟨t.2.2, hR.idlt t ht⟩ : Fin m) = e := Fin.ext hte
  obtain ⟨h1, h2⟩ := hR.ends t ht (hR.idlt t ht)
  rw [hid] at h1 h2
  exact ⟨h1 ▸ (hLt t ht).1, h2 ▸ (hLt t ht).2⟩

lemma listed_iff (hR : RepL G B Y Lb l) (e : Fin m) :
    Listed l e ↔ (e ∈ Y ∧ Lb (G.ends e).1 ≠ Lb (G.ends e).2) :=
  (hR.cover e).symm

lemma vtx_eq {x : Fin n} (hx : Lb x < n') : (vtx n' hn Lb x).val = Lb x := Nat.mod_eq_of_lt hx

lemma ends_listed {e : Fin m} (he : Listed l e) :
    (bridgeG G n' hn Lb l).ends e = (vtx n' hn Lb (G.ends e).1, vtx n' hn Lb (G.ends e).2) := by
  simp [bridgeG, he, vtx]

lemma ends_unlisted {e : Fin m} (he : ¬Listed l e) :
    (bridgeG G n' hn Lb l).ends e = (⟨0, hn⟩, ⟨0, hn⟩) := by
  simp [bridgeG, he]

lemma joined_of_lb (hR : RepL G B Y Lb l) {x y : Fin n} (h : Lb x = Lb y) {F : Finset (Fin m)} :
    G.Joined (B ∪ F) x y :=
  KKTNode13.joined_mono subset_union_left ((hR.lab x y).1 h)

lemma lb_eq_of_unlisted (hR : RepL G B Y Lb l) {e : Fin m} (heY : e ∈ Y) (he : ¬Listed l e) :
    Lb (G.ends e).1 = Lb (G.ends e).2 := by
  by_contra hne
  exact he ((listed_iff hR e).2 ⟨heY, hne⟩)

lemma vtx_inj {x y : Fin n} (hx : Lb x < n') (hy : Lb y < n')
    (h : vtx n' hn Lb x = vtx n' hn Lb y) : Lb x = Lb y := by
  have := congrArg Fin.val h
  rw [vtx_eq (hn := hn) hx, vtx_eq (hn := hn) hy] at this
  exact this

/-- Forward bridge: a path in `G` through `B ∪ F` from a vertex with label `< n'`. -/
lemma bridge_fwd (hR : RepL G B Y Lb l) (hLt : KKTNode.ListLT l n') {F : Finset (Fin m)}
    (hFY : F ⊆ Y) {x y : Fin n} (hx : Lb x < n') (h : G.Joined (B ∪ F) x y) :
    Lb y < n' ∧ (bridgeG G n' hn Lb l).Joined F (vtx n' hn Lb x) (vtx n' hn Lb y) := by
  unfold Multigraph.Joined at h
  induction h with
  | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
  | tail _ hab ih =>
    rename_i b c _
    obtain ⟨hb, hj⟩ := ih
    obtain ⟨e, he, hends⟩ := hab
    rcases mem_union.1 he with heB | heF
    · -- a `B`-edge keeps the label
      have hbc : Lb b = Lb c := by
        rw [hR.lab]
        rcases hends with h | h
        · exact Relation.ReflTransGen.single ⟨e, heB, Or.inl h⟩
        · exact Relation.ReflTransGen.single ⟨e, heB, Or.inr h⟩
      refine ⟨hbc ▸ hb, ?_⟩
      have : vtx n' hn Lb b = vtx n' hn Lb c := by simp [vtx, hbc]
      exact this ▸ hj
    · by_cases hl : Listed l e
      · obtain ⟨h1, h2⟩ := listed_lt hR hLt hl
        have hE := ends_listed (G := G) (Lb := Lb) (hn := hn) hl
        rcases hends with h | h
        · rw [h] at h1 h2 hE
          refine ⟨h2, hj.tail ⟨e, heF, Or.inl hE⟩⟩
        · rw [h] at h1 h2 hE
          refine ⟨h1, hj.tail ⟨e, heF, Or.inr hE⟩⟩
      · have hq := lb_eq_of_unlisted hR (hFY heF) hl
        have hbc : Lb b = Lb c := by
          rcases hends with h | h
          · rw [h] at hq; exact hq
          · rw [h] at hq; exact hq.symm
        refine ⟨hbc ▸ hb, ?_⟩
        have : vtx n' hn Lb b = vtx n' hn Lb c := by simp [vtx, hbc]
        exact this ▸ hj

/-- Backward bridge. -/
lemma bridge_bwd (hR : RepL G B Y Lb l) (hLt : KKTNode.ListLT l n') {F : Finset (Fin m)}
    {x : Fin n} (hx : Lb x < n') {b : Fin n'}
    (h : (bridgeG G n' hn Lb l).Joined F (vtx n' hn Lb x) b) :
    ∀ y, vtx n' hn Lb y = b → Lb y < n' → G.Joined (B ∪ F) x y := by
  unfold Multigraph.Joined at h
  induction h with
  | refl =>
    intro y hy hyl
    exact joined_of_lb hR (vtx_inj hx hyl hy.symm)
  | tail _ hbc ih =>
    rename_i b c _
    intro y hy hyl
    obtain ⟨e, heF, hends⟩ := hbc
    by_cases hl : Listed l e
    · obtain ⟨h1, h2⟩ := listed_lt hR hLt hl
      rw [ends_listed (hn := hn) hl] at hends
      have edge : G.Joined (B ∪ F) (G.ends e).1 (G.ends e).2 :=
        Relation.ReflTransGen.single ⟨e, mem_union_right _ heF, Or.inl rfl⟩
      rcases hends with h | h
      · obtain ⟨hb1, hc1⟩ := Prod.mk.inj h
        have hxu := ih _ hb1 h1
        have hvy : Lb (G.ends e).2 = Lb y := vtx_inj h2 hyl (hc1.trans hy.symm)
        exact (hxu.trans edge).trans (joined_of_lb hR hvy)
      · obtain ⟨hb1, hc1⟩ := Prod.mk.inj h
        have hxv := ih _ hc1 h2
        have huy : Lb (G.ends e).1 = Lb y := vtx_inj h1 hyl (hb1.trans hy.symm)
        have edge' : G.Joined (B ∪ F) (G.ends e).2 (G.ends e).1 := by
          exact Relation.ReflTransGen.single ⟨e, mem_union_right _ heF, Or.inr rfl⟩
        exact (hxv.trans edge').trans (joined_of_lb hR huy)
    · rw [ends_unlisted hl] at hends
      have hbc' : b = c := by
        rcases hends with h | h
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [← h1, ← h2]
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [← h1, ← h2]
      exact ih y (hy.trans hbc'.symm) hyl

/-- **The bridge**: connectivity through `B ∪ F` in `G` equals connectivity through `F` in the
list graph, between vertices with labels `< n'`. -/
theorem bridge_joined (hR : RepL G B Y Lb l) (hLt : KKTNode.ListLT l n') {F : Finset (Fin m)}
    (hFY : F ⊆ Y) {x y : Fin n} (hx : Lb x < n') (hy : Lb y < n') :
    G.Joined (B ∪ F) x y ↔
      (bridgeG G n' hn Lb l).Joined F (vtx n' hn Lb x) (vtx n' hn Lb y) :=
  ⟨fun h => (bridge_fwd hR hLt hFY hx h).2, fun h => bridge_bwd hR hLt hx h y rfl hy⟩

/-- Connectivity through the empty set is equality. -/
lemma joined_empty {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : Multigraph V E) {a b : V} : H.Joined ∅ a b ↔ a = b := by
  constructor
  · intro h
    unfold Multigraph.Joined at h
    induction h with
    | refl => rfl
    | tail _ hab ih => obtain ⟨e, he, _⟩ := hab; exact absurd he (Finset.notMem_empty e)
  · rintro rfl; exact Relation.ReflTransGen.refl

/-- The condition of `msfOf`/`lightB` agrees for an edge of `Y` with any `H ⊆ Y`. -/
lemma cond_bridge (hR : RepL G B Y Lb l) (hLt : KKTNode.ListLT l n') {H : Finset (Fin m)}
    (hHY : H ⊆ Y) {e : Fin m} (heY : e ∈ Y) :
    G.Joined (B ∪ H) (G.ends e).1 (G.ends e).2 ↔
      (bridgeG G n' hn Lb l).Joined (∅ ∪ H) ((bridgeG G n' hn Lb l).ends e).1
        ((bridgeG G n' hn Lb l).ends e).2 := by
  rw [empty_union]
  by_cases hl : Listed l e
  · obtain ⟨h1, h2⟩ := listed_lt hR hLt hl
    rw [ends_listed (hn := hn) hl]
    exact bridge_joined hR hLt hHY h1 h2
  · rw [ends_unlisted hl]
    exact ⟨fun _ => Relation.ReflTransGen.refl,
      fun _ => joined_of_lb hR (lb_eq_of_unlisted hR heY hl)⟩

/-- **The forest is the same in the list graph.** -/
theorem msfOf_bridge (hR : RepL G B Y Lb l) (hLt : KKTNode.ListLT l n') {wt : Fin m → ℝ}
    {S : Finset (Fin m)} (hSY : S ⊆ Y) :
    KKTRec.msfOf (bridgeG G n' hn Lb l) wt ∅ S = KKTRec.msfOf G wt B S := by
  ext e
  unfold KKTRec.msfOf
  simp only [mem_filter]
  refine and_congr_right fun heS => not_congr ?_
  exact (cond_bridge hR hLt ((filter_subset _ _).trans hSY) (hSY heS)).symm

/-- **The light set is the same in the list graph.** -/
theorem lightB_bridge (hR : RepL G B Y Lb l) (hLt : KKTNode.ListLT l n') {wt : Fin m → ℝ}
    {F : Finset (Fin m)} (hFY : F ⊆ Y) :
    KKTRec.lightB (bridgeG G n' hn Lb l) wt ∅ F Y = KKTRec.lightB G wt B F Y := by
  ext e
  unfold KKTRec.lightB
  simp only [mem_filter]
  refine and_congr_right fun heY => not_congr ?_
  exact (cond_bridge hR hLt ((filter_subset _ _).trans hFY) heY).symm

/-- **To the list graph**: the list represents `(∅, Y)` there, labels bounded everywhere. -/
theorem RepL.toBridge (hR : RepL G B Y Lb l) (hLt : KKTNode.ListLT l n') :
    RepL (bridgeG G n' hn Lb l) ∅ Y (fun x => x.val) l where
  lab x y := by rw [joined_empty]; exact Fin.val_inj
  idlt := hR.idlt
  nodup := hR.nodup
  ends t ht h := by
    have hl : Listed l ⟨t.2.2, h⟩ := ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := listed_lt hR hLt hl
    obtain ⟨e1, e2⟩ := hR.ends t ht h
    rw [ends_listed (hn := hn) hl]
    exact ⟨by rw [vtx_eq (hn := hn) h1, e1], by rw [vtx_eq (hn := hn) h2, e2]⟩
  cover e := by
    constructor
    · rintro ⟨heY, hne⟩
      by_contra hl
      rw [ends_unlisted hl] at hne
      exact hne rfl
    · intro hl
      obtain ⟨heY, hne⟩ := (listed_iff hR e).1 hl
      obtain ⟨h1, h2⟩ := listed_lt hR hLt hl
      rw [ends_listed (hn := hn) hl]
      refine ⟨heY, ?_⟩
      rw [vtx_eq (hn := hn) h1, vtx_eq (hn := hn) h2]
      exact hne

/-- **Back from the list graph.** -/
theorem RepL.ofBridge (hR : RepL G B Y Lb l) (hLt : KKTNode.ListLT l n') {Z : Finset (Fin m)}
    (hZY : Z ⊆ Y) {l' : List (ℕ × ℕ × ℕ)}
    (h' : RepL (bridgeG G n' hn Lb l) ∅ Z (fun x => x.val) l') :
    RepL G B Z Lb l' ∧ KKTNode.ListLT l' n' := by
  -- an output identifier is listed in the input
  have hlist : ∀ t ∈ l', ∀ h : t.2.2 < m, Listed l ⟨t.2.2, h⟩ := by
    intro t ht h
    obtain ⟨_, hne⟩ := (h'.cover ⟨t.2.2, h⟩).2 ⟨t, ht, rfl⟩
    by_contra hl
    rw [ends_unlisted hl] at hne
    exact hne rfl
  refine ⟨⟨hR.lab, h'.idlt, h'.nodup, fun t ht h => ?_, fun e => ?_⟩, fun t ht => ?_⟩
  · have hl := hlist t ht h
    obtain ⟨h1, h2⟩ := listed_lt hR hLt hl
    obtain ⟨e1, e2⟩ := h'.ends t ht h
    rw [ends_listed (hn := hn) hl] at e1 e2
    exact ⟨by rw [e1, vtx_eq (hn := hn) h1], by rw [e2, vtx_eq (hn := hn) h2]⟩
  · rw [← h'.cover e]
    refine and_congr_right fun heZ => ?_
    by_cases hl : Listed l e
    · obtain ⟨h1, h2⟩ := listed_lt hR hLt hl
      rw [ends_listed (hn := hn) hl]
      rw [vtx_eq (hn := hn) h1, vtx_eq (hn := hn) h2]
    · rw [ends_unlisted hl, lb_eq_of_unlisted hR (hZY heZ) hl]
      simp
  · have h := h'.idlt t ht
    obtain ⟨e1, e2⟩ := h'.ends t ht h
    exact ⟨e1 ▸ Fin.isLt _, e2 ▸ Fin.isLt _⟩

end Bridge

/-! ### The light filter at the listed-label bound -/

section LightT

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {wt : Fin m → ℝ}
  {Lb : Fin n → ℕ}

/-- **The light filter with only the listed-label bound.** As `lightNodeR_triple`, with
`ListLT l n'` in place of `∀ x, Lb x < n'`; the output again has labels `< n'`. -/
theorem lightNodeRT_triple {L K O Z M n' RB B0 Oout w₀ w₁ : ℕ} (S0 : State) (hn : 0 < n')
    (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLt : KKTNode.ListLT (listAt S0.mem L M) n')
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
        KKTNode.ListLT (listAt st.mem Oout (st.regs 57)) n' ∧
        (∀ x, 2 ^ w₁ ≤ x → (x < Oout ∨ Oout + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        st.regs 200 = n' ∧ st.regs 201 = M)
      (lightCost n' M + 21) := by
  set l := listAt S0.mem L M with hl
  set G' := bridgeG G n' hn Lb l with hG'
  have hR' : RepL G' ∅ Y (fun x => x.val) l := RepL.toBridge hR hLt
  have hmsf : KKTRec.msfOf G' wt ∅ S = KKTRec.msfOf G wt B S := msfOf_bridge hR hLt hSY
  have hflag' : ∀ e : Fin m, S0.mem (K + e) = if e ∈ KKTRec.msfOf G' wt ∅ S then 1 else 0 := by
    intro e; rw [hmsf]; exact hflagF e
  have t := KKTNode.lightNodeR_triple (p := p) (ω := ω) (G := G') (B := ∅) (Y := Y) (wt := wt)
    (Lb := fun x => x.val) (L := L) (K := K) (O := O) (Z := Z) (M := M) (n' := n') (RB := RB)
    (B0 := B0) (Oout := Oout) (w₀ := w₀) (w₁ := w₁) S0 hn h200 h201 hR' hinj (fun x => x.2)
    hSY hW hflag' hZ hZO hOL hOK hKw hRB hRBw hL hnw hBw h01 h1 hZL hLgw hBm hW0 hZ0 hZw hLhi
    hOhi hOo dLO hO1
  refine triple_conseq t (fun _ h => h) (fun o st h => ?_) le_rfl
  obtain ⟨ho, hrep, hfr, hrfr, hpos, h200', h201'⟩ := h
  have hFY : KKTRec.msfOf G wt B S ⊆ Y := (KKTRec.msfOf_subset _ _).trans hSY
  rw [hmsf, lightB_bridge hR hLt hFY] at hrep
  have hLY : KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y ⊆ Y := by
    intro e he; unfold KKTRec.lightB at he; exact (mem_filter.1 he).1
  obtain ⟨hrepG, hltG⟩ := RepL.ofBridge hR hLt hLY hrep
  exact ⟨ho, hrepG, hltG, hfr, hrfr, hpos, h200', h201'⟩

end LightT

/-! ### The Borůvka selection with its length in register 201 -/

section SelR

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}


/-- The selection pass reading the node length from register `201`. -/
def selListR (L FL O : ℕ) : Stmt :=
  .seq (KKTNode.filtProgR (KKTNode.keepPre L FL 56) O) (KKTNode16.flagProg O FL 0 57)

/-- The constant selection pass and the register one agree syntactically. -/
lemma selList_sag (L FL O M : ℕ) :
    KKTNode.SAg (fun c r => r = 201 ∧ c = M) (KKTNode16.selList L FL O M) (selListR L FL O) :=
  KKTNode.SAg.seq (KKTNode.SAg.seq (KKTNode.SAg.refl _)
    (KKTNode.SAg.seq (KKTNode.SAg.assign (KKTNode.EAg.creg ⟨rfl, rfl⟩)) (KKTNode.SAg.refl _)))
    (KKTNode.SAg.refl _)

lemma selList_noWr (L FL O M : ℕ) :
    KKTNode.NoWr (fun c r => r = 201 ∧ c = M) (KKTNode16.selList L FL O M) := by
  rintro c r ⟨rfl, -⟩
  simp [KKTNode16.selList, KKTNode16.flagProg, KKTNode16.flagBody, KKTNode.keepList, KKTNode.filtProg, KKTNode.keepPre,
    KKTNode.tailS, Stmt.Writes]

/-- **Register-length Borůvka selection.** As `KKTNode16.selList_triple`, from a state whose
register `201` holds the node length `M`. -/
theorem selListR_triple {L FL O M : ℕ} (S0 : State) (h201 : S0.regs 201 = M)
    (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w)
    (dLO : Disj L (3 * M) O (3 * M))
    (hK : ∀ j < M, FL + KKTNode.keyOf S0.mem L 56 j < 2 ^ w)
    (hKO : ∀ j < M, FL + KKTNode.keyOf S0.mem L 56 j < O ∨ O + 3 * M ≤ FL + KKTNode.keyOf S0.mem L 56 j)
    (h01 : ∀ j < M, KKTNode.kbOf S0.mem L FL 56 j ≤ 1) :
    Triple w p ω (· = S0) (selListR L FL O)
      (fun o st => o = .normal ∧ listAt st.mem O (st.regs 57) = KKTNode16.selOf S0.mem L FL M ∧
        (∀ t ∈ KKTNode16.selOf S0.mem L FL M, st.mem (FL + t.2.2) = 0) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → (∀ t ∈ KKTNode16.selOf S0.mem L FL M, FL + t.2.2 ≠ x) →
          st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧ st.pos = S0.pos)
      (M * 148 + 29) := by
  have base := KKTNode16.selList_triple (w := w) (p := p) (ω := ω) (L := L) (FL := FL) (O := O)
    (M := M) S0 hO hL dLO hK hKO h01
  refine KKTNode.triple_of_sag (selList_sag L FL O M) (selList_noWr L FL O M) ?_ base
  rintro st rfl c r ⟨rfl, rfl⟩
  exact ⟨h201, by omega⟩

end SelR

end

end ExactMinCut.Model.Programs.KKTNode19

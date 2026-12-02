import Mathlib
import ExactMinCut.Model.Programs.KKTNode6

/-!
# Compacted-list KKT node, part 7: the light filter on a node list

**Mathematics (`light_listG`).** On a node list representing `(B, Y)` (index form `Rep`), the
list graph `listG` (vertices = node labels, edge `j` = listed triple `j`) decides lightness:
list edge `j` is light for the listed forest edges (those whose original edge lies in `F ⊆ Y`)
in `listG` exactly when its original edge lies in `KKTRec.lightB G w B F Y`. So a light filter run
on the list graph computes the light edges of the node.

**Machine passes.**
* `idKeep`: keep the listed edges whose original identifier is flagged in an identifier-indexed
  flag array (extracting the forest edges of the node list).
* `ixKeep`: keep the listed edges whose *list index* is flagged in an index-indexed flag array
  (keeping the edges a light filter marked).
* `lightStage`: if the index flags are the indicators of `lightFor` on the list graph, `ixKeep`
  writes a list representing `(B, lightB G w B F Y)`.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTMachine (Disj)
open ExactMinCut.Model.Programs.KKTFull (eval_bin eval_load eval_const)

noncomputable section

/-! ### Lightness on the list graph -/

section LightList

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {w : Fin m → ℝ}
  {Lb : Fin n → ℕ} {M n' : ℕ} {u v id : ℕ → ℕ} {R : ℕ → ℝ}

/-- Quotient connectivity ignores loops. -/
lemma joined_drop_loops {V E W : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype W] [DecidableEq W] (G : Multigraph V E) (π : V → W) (H : Finset E) (a b : W) :
    (G.quotient π).Joined H a b ↔
      (G.quotient π).Joined (H.filter fun e => π (G.ends e).1 ≠ π (G.ends e).2) a b := by
  constructor
  · intro h
    refine Section08.joined_lift _ (fun e he => ?_) h
    by_cases hl : π (G.ends e).1 ≠ π (G.ends e).2
    · exact Section08.joined_of_mem _ (mem_filter.2 ⟨he, hl⟩)
    · rw [ne_eq, not_not] at hl
      show (G.quotient π).Joined _ (π (G.ends e).1) (π (G.ends e).2)
      rw [hl]; exact Relation.ReflTransGen.refl
  · exact Section08.joined_mono _ (filter_subset _ _)

/-- The listed forest edges: list indices whose original edge lies in `F`. -/
def forestIx (hR : Rep G B Y w Lb M u v id R) (F : Finset (Fin m)) : Finset (Fin M) :=
  univ.filter fun j : Fin M => (⟨id j, hR.idlt j j.2⟩ : Fin m) ∈ F

/-- **Lightness on the list graph is lightness on the node.** -/
theorem light_listG (hR : Rep G B Y w Lb M u v id R) (hLb : ∀ x, Lb x < n') (hn : 0 < n')
    (F : Finset (Fin m)) (hFY : F ⊆ Y) (j : Fin M) :
    j ∈ lightFor (listG n' M hn u v) (forestIx hR F) univ (fun j : Fin M => R j) ↔
      (⟨id j, hR.idlt j j.2⟩ : Fin m) ∈ KKTRec.lightB G w B F Y := by
  classical
  set e : Fin m := ⟨id j, hR.idlt j j.2⟩ with he
  set π := piL Lb hLb with hπdef
  have hπ0 : ∀ a b, π a = π b ↔ G.Joined B a b := fun a b => by
    rw [← hR.lab]; simp [hπdef, piL, Fin.ext_iff]
  have heY : e ∈ Y := ((hR.cover e).2 ⟨j, j.2, rfl⟩).1
  set H := KKTRec.heavier w F e with hH
  set H' := H.filter fun f => π (G.ends f).1 ≠ π (G.ends f).2 with hH'
  have hS : ∀ f ∈ H', f ∈ Y ∧ Lb (G.ends f).1 ≠ Lb (G.ends f).2 := fun f hf => by
    obtain ⟨hfH, hne⟩ := mem_filter.1 hf
    refine ⟨hFY (mem_filter.1 hfH).1, fun h => hne ?_⟩
    simp [hπdef, piL, h]
  -- the listed indices of `H'` are the heavier listed forest edges
  have hidx : (univ.filter fun j' : Fin M => (⟨id j', hR.idlt j' j'.2⟩ : Fin m) ∈ H') =
      (forestIx hR F).filter fun j' : Fin M => R j < R j' := by
    ext j'
    simp only [forestIx, mem_filter, mem_univ, true_and, hH', hH, KKTRec.heavier]
    have hw1 : R j = w e := hR.wt j j.2
    have hw2 : R j' = w ⟨id j', hR.idlt j' j'.2⟩ := hR.wt j' j'.2
    have hnl : Lb (G.ends ⟨id j', hR.idlt j' j'.2⟩).1 ≠ Lb (G.ends ⟨id j', hR.idlt j' j'.2⟩).2 :=
      ((hR.cover _).2 ⟨j', j'.2, rfl⟩).2
    have hnl' : π (G.ends ⟨id j', hR.idlt j' j'.2⟩).1 ≠ π (G.ends ⟨id j', hR.idlt j' j'.2⟩).2 :=
      fun h => hnl (by simpa [hπdef, piL, Fin.ext_iff] using h)
    rw [hw1, hw2]
    tauto
  have hends : (listG n' M hn u v).ends j = (G.quotient π).ends e := listG_ends hR hLb hn j
  have key : G.Joined (B ∪ H) (G.ends e).1 (G.ends e).2 ↔
      (listG n' M hn u v).Joined ((forestIx hR F).filter fun j' : Fin M => R j < R j')
        ((listG n' M hn u v).ends j).1 ((listG n' M hn u v).ends j).2 := by
    rw [union_comm, joined_quotient_iff hπ0, joined_drop_loops, ← hH',
      joined_list hR hLb hn H' hS, hidx, hends]
    rfl
  simp only [lightFor, KKTRec.lightB, mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨heY, fun hj => h (key.1 hj)⟩
  · rintro ⟨-, h⟩; exact fun hj => h (key.2 hj)

end LightList

/-! ### Keep passes driven by a flag array -/

section Keep

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `K + reg r`. -/
def aK (K r : ℕ) : Expr := .bin .add (.const K) (.reg r)

/-- Load triple `reg 50` of the list at `L` into registers 54–56 and the keep bit from the flag
array at `K`, indexed by register `r` (`r = 50`: the list index; `r = 56`: the identifier). -/
def keepPre (L K r : ℕ) : Stmt :=
  .seq (.assign 54 (.load (aT L 50 0))) (.seq (.assign 55 (.load (aT L 50 1)))
    (.seq (.assign 56 (.load (aT L 50 2))) (.assign 53 (.load (aK K r)))))

/-- The flag index used at step `j`. -/
def keyOf (mem : ℕ → ℕ) (L r j : ℕ) : ℕ := if r = 50 then j else mem (ad L j 2)

/-- The keep bit at step `j`. -/
def kbOf (mem : ℕ → ℕ) (L K r j : ℕ) : ℕ := mem (K + keyOf mem L r j)

theorem keepPre_spec {L K r O M : ℕ} (S0 : State) (hr : r = 50 ∨ r = 56)
    (_hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M))
    (hK : ∀ j < M, K + keyOf S0.mem L r j < 2 ^ w)
    (hKO : ∀ j < M, K + keyOf S0.mem L r j < O ∨ O + 3 * M ≤ K + keyOf S0.mem L r j) :
    PreSpec w p ω (keepPre L K r) O M 0 40 (kbOf S0.mem L K r) (fun j => entry S0.mem L j) S0 := by
  intro k hk st hst
  obtain ⟨g50, g51, gkM, gpos, g57, glist, gF, gR⟩ := hst
  unfold Disj at dLO
  have rd : ∀ t ≤ 2, st.mem (ad L k t) = S0.mem (ad L k t) := fun t ht =>
    gF _ (by simp [ad]; omega)
  have hb : L + 3 * k + 3 < 2 ^ w := by omega
  set a0 := S0.mem (ad L k 0)
  set a1 := S0.mem (ad L k 1)
  set a2 := S0.mem (ad L k 2)
  set s1 : State := { st with regs := Function.update st.regs 54 a0 } with hs1
  set s2 : State := { s1 with regs := Function.update s1.regs 55 a1 } with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 56 a2 } with hs3
  set kv : ℕ := S0.mem (K + keyOf S0.mem L r k) with hkv
  set s4 : State := { s3 with regs := Function.update s3.regs 53 kv } with hs4
  have l1 : (Expr.load (aT L 50 0)).eval w st = some a0 := by
    rw [eval_load st (aT_ev st g50 (by norm_num) hb)]; simp [rd 0 (by norm_num), a0]
  have l2 : (Expr.load (aT L 50 1)).eval w s1 = some a1 := by
    rw [eval_load s1 (aT_ev s1 (by simp [hs1, g50]) (by norm_num) hb)]
    simp [hs1, rd 1 (by norm_num), a1]
  have l3 : (Expr.load (aT L 50 2)).eval w s2 = some a2 := by
    rw [eval_load s2 (aT_ev s2 (by simp [hs2, hs1, g50]) (by norm_num) hb)]
    simp [hs2, hs1, rd 2 (by norm_num), a2]
  have hreg : s3.regs r = keyOf S0.mem L r k := by
    rcases hr with rfl | rfl
    · simp [hs3, hs2, hs1, g50, keyOf]
    · simp [hs3, keyOf, a2]
  have l4 : (Expr.load (aK K r)).eval w s3 = some kv := by
    have : (aK K r).eval w s3 = some (K + keyOf S0.mem L r k) := by
      have hc := eval_const (w := w) s3 (show K < 2 ^ w by have := hK k hk; omega)
      have hrr : (Expr.reg r).eval w s3 = some (keyOf S0.mem L r k) := by
        simp [Expr.eval, hreg]
      simpa [aK, BinOp.eval] using eval_bin .add s3 hc hrr (by
        simp only [BinOp.eval]; exact hK k hk)
    rw [eval_load s3 this]
    simp [hs3, hs2, hs1, hkv, gF _ (hKO k hk)]
  refine ⟨s4, triple_cost_mono (CCLin.T_seq (CCLin.T_assign l1) (CCLin.T_seq
      (CCLin.T_assign l2) (CCLin.T_seq (CCLin.T_assign l3) (CCLin.T_assign l4)))) ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Expr.size, aT, aK]
  · simp [hs4, kbOf, hkv]
  · simp [hs4, hs3, hs2, hs1, entry, a0]
  · simp [hs4, hs3, hs2, entry, a1]
  · simp [hs4, hs3, entry, a2]
  · simp [hs4, hs3, hs2, hs1, g50]
  · simp [hs4, hs3, hs2, hs1, g51]
  · simp [hs4, hs3, hs2, hs1]
  · simp [hs4, hs3, hs2, hs1]
  · simp [hs4, hs3, hs2, hs1]
  · simp [hs4, hs3, hs2, hs1, gpos]

/-- **A keep pass.** -/
def keepList (L K r O M : ℕ) : Stmt := filtProg (keepPre L K r) O M

/-- **The keep pass keeps exactly the flagged triples.** If every flag is `0` or `1`, the output
list at `O` is the input list at `L` filtered by its flags, in order. -/
theorem keepList_triple {L K r O M : ℕ} (S0 : State) (hr : r = 50 ∨ r = 56)
    (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M))
    (hK : ∀ j < M, K + keyOf S0.mem L r j < 2 ^ w)
    (hKO : ∀ j < M, K + keyOf S0.mem L r j < O ∨ O + 3 * M ≤ K + keyOf S0.mem L r j)
    (h01 : ∀ j < M, kbOf S0.mem L K r j ≤ 1) :
    Triple w p ω (· = S0) (keepList L K r O M)
      (fun o st => o = .normal ∧
        listAt st.mem O (st.regs 57) = (List.range M).filterMap (fun j =>
          if kbOf S0.mem L K r j = 1 then some (entry S0.mem L j) else none) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos)
      (M * (40 + 64) + 20) := by
  set kb : ℕ → ℕ := fun j => if j < M then kbOf S0.mem L K r j else 0 with hkbd
  have hk : ∀ j, kb j ≤ 1 := fun j => by
    simp only [hkbd]; split_ifs with h
    · exact h01 j h
    · omega
  have hkept : kept kb (fun j => entry S0.mem L j) M = (List.range M).filterMap (fun j =>
      if kbOf S0.mem L K r j = 1 then some (entry S0.mem L j) else none) := by
    unfold kept
    refine List.filterMap_congr (fun j hj => ?_)
    have : j < M := List.mem_range.1 hj
    simp [hkbd, this]
  have hspec : ∀ S : State, S.mem = S0.mem → S.rmem = S0.rmem → S.pos = S0.pos →
      PreSpec w p ω (keepPre L K r) O M 0 40 kb (fun j => entry S0.mem L j) S := by
    intro S hm hrm hp
    have h := keepPre_spec (p := p) (ω := ω) (O := O) S hr hO hL dLO (by rw [hm]; exact hK)
      (by rw [hm]; exact hKO)
    rw [hm] at h
    have hkeq : ∀ k ≤ M, kept kb (fun j => entry S0.mem L j) k =
        kept (kbOf S0.mem L K r) (fun j => entry S0.mem L j) k := fun k hk => by
      unfold kept
      refine List.filterMap_congr (fun j hj => ?_)
      have : j < M := by have := List.mem_range.1 hj; omega
      simp [hkbd, this]
    intro k hk' st hst
    have hst' : FJ O M 0 (kbOf S0.mem L K r) (fun j => entry S0.mem L j) S k st := by
      unfold FJ at hst ⊢; rw [← hkeq k hk'.le]; exact hst
    obtain ⟨st', t, r53, rest⟩ := h k hk' st hst'
    refine ⟨st', t, ?_, rest⟩
    rw [r53]; simp [hkbd, hk']
  have h := filtProg_triple (p := p) (ω := ω) (pre := keepPre L K r) (d := 0) (Bp := 40)
    (kb := kb) (tr := fun j => entry S0.mem L j) S0 hO hk hspec
  refine triple_conseq h (fun _ h => h) (fun o st ⟨ho, h57, hl, hF, hR, hP⟩ => ?_) le_rfl
  rw [hkept] at h57 hl
  exact ⟨ho, by rw [h57]; exact hl, hF, hR, by rw [hP]; ring⟩

end Keep

/-! ### The light stage -/

section LightStage

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma filterMap_range_eq {α : Type*} (f : ℕ → α) (P : ℕ → Prop) [DecidablePred P]
    (q : α → Bool) : ∀ M, (∀ j < M, (q (f j) = true ↔ P j)) →
    (List.range M).filterMap (fun j => if P j then some (f j) else none) =
      (List.ofFn fun i : Fin M => f i).filter q
  | 0, _ => by simp
  | M + 1, h => by
    rw [List.range_succ, List.filterMap_append, List.ofFn_succ', List.concat_eq_append,
      List.filter_append, filterMap_range_eq f P q M (fun j hj => h j (by omega))]
    congr 1
    by_cases hP : P M
    · have := (h M (by omega)).2 hP
      simp [hP, this]
    · have : q (f M) = false := by
        cases hq : q (f M)
        · rfl
        · exact absurd ((h M (by omega)).1 hq) hP
      simp [hP, this]

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {wt : Fin m → ℝ}
  {Lb : Fin n → ℕ} {n' : ℕ}

/-- **The light stage.** Suppose the list at `L` (length `M`) represents `(B, Y)`, its weights are
`R`, `F ⊆ Y`, and the flags at `K + j` are the indicators of lightness of list edge `j` on the
list graph for the listed edges of `F`. Then the keep pass on these flags writes, at `O`, a list
representing `(B, lightB G wt B F Y)`. -/
theorem lightStage {L K O M : ℕ} (S0 : State)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (R : ℕ → ℝ)
    (hwt : ∀ j < M, ∀ h : (entry S0.mem L j).2.2 < m, R j = wt ⟨_, h⟩)
    (hLb : ∀ x, Lb x < n') (hn : 0 < n') (F : Finset (Fin m)) (hFY : F ⊆ Y)
    (hflag : ∀ j (hj : j < M), S0.mem (K + j) = Light.ind ((⟨j, hj⟩ : Fin M) ∈
      lightFor (listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1))
        (forestIx (repOfL hR wt R hwt) F) univ (fun j : Fin M => R j)))
    (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M))
    (hK : K + M < 2 ^ w) (hKO : K + M ≤ O ∨ O + 3 * M ≤ K) :
    Triple w p ω (· = S0) (keepList L K 50 O M)
      (fun o st => o = .normal ∧
        RepL G B (KKTRec.lightB G wt B F Y) Lb (listAt st.mem O (st.regs 57)) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos)
      (M * (40 + 64) + 20) := by
  classical
  have hR' := repOfL hR wt R hwt
  have key : ∀ j < M, keyOf S0.mem L 50 j = j := fun j _ => by simp [keyOf]
  have h01 : ∀ j < M, kbOf S0.mem L K 50 j ≤ 1 := fun j hj => by
    simp only [kbOf, key j hj, hflag j hj, Light.ind]; split_ifs <;> omega
  have h := keepList_triple (p := p) (ω := ω) S0 (Or.inl rfl) hO hL dLO
    (fun j hj => by rw [key j hj]; omega) (fun j hj => by rw [key j hj]; omega) h01
  set q : ℕ × ℕ × ℕ → Bool := fun t =>
    decide (∃ h : t.2.2 < m, (⟨t.2.2, h⟩ : Fin m) ∈ KKTRec.lightB G wt B F Y) with hqd
  have hq : ∀ t ∈ listAt S0.mem L M, ∀ h : t.2.2 < m,
      q t = true ↔ (⟨t.2.2, h⟩ : Fin m) ∈ KKTRec.lightB G wt B F Y := fun t _ h => by
    simp only [hqd, decide_eq_true_eq]
    exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨h, h'⟩⟩
  have hlist : (List.range M).filterMap (fun j =>
      if kbOf S0.mem L K 50 j = 1 then some (entry S0.mem L j) else none) =
      (listAt S0.mem L M).filter q := by
    unfold listAt
    refine filterMap_range_eq _ _ q M (fun j hj => ?_)
    have hl := light_listG hR' hLb hn F hFY ⟨j, hj⟩
    have hind : S0.mem (K + j) = Light.ind ((⟨(entry S0.mem L j).2.2, hR'.idlt j hj⟩ : Fin m) ∈
        KKTRec.lightB G wt B F Y) := by
      rw [hflag j hj]; unfold Light.ind
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hl.1 h1) h2
      · exact absurd (hl.2 h2) h1
      · rfl
    rw [show kbOf S0.mem L K 50 j = S0.mem (K + j) by simp [kbOf, keyOf], hind]
    simp only [hqd, decide_eq_true_eq]
    by_cases hc : (⟨(entry S0.mem L j).2.2, hR'.idlt j hj⟩ : Fin m) ∈ KKTRec.lightB G wt B F Y
    · unfold Light.ind; split_ifs; exact ⟨fun _ => rfl, fun _ => ⟨_, hc⟩⟩
    · unfold Light.ind; split_ifs
      exact ⟨fun ⟨_, hm⟩ => absurd hm hc, fun h => absurd h (by norm_num)⟩
  refine triple_conseq h (fun _ h => h) (fun o st ⟨ho, hl, hF, hrm, hp⟩ => ?_) le_rfl
  rw [hlist] at hl
  exact ⟨ho, hl ▸ hR.light wt F q hq, hF, hrm, hp⟩

end LightStage

end

end ExactMinCut.Model.Programs.KKTNode

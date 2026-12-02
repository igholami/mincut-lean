import Mathlib
import ExactMinCut.Model.Programs.KKTNode7
import ExactMinCut.Model.Programs.PathMinLift
import ExactMinCut.Graph.KKTCost

/-!
# Compacted-list KKT node, part 8: the fast verifier on a node list

**Mathematics.**
* `forestIx_forest`: the listed edges of the forest `msfOf G w B S` (`S ⊆ Y`) form a forest of the
  list graph of a list representing `(B, Y)` (via `KKTCost.card_add_compCount_of_indep` on the list
  graph, whose hypothesis is `light_listG`).
* `forestG`, `forestG_forest`, `image_forestEmb`: the forest as a multigraph `GF` on the labels,
  with an edge map `ι` into the list graph (`GF.ends j = listG.ends (ι j)`, `image ι univ` = the
  listed forest edges).

**Machine.**
* `kktVerifyFast_below`: every store address of `KKTV.kktVerifyFast` is checked arithmetic or a
  register in `{9, 28}`; with `exec_widen` and `below_frame`, a run at a smaller word size `w₁`
  leaves memory at addresses `≥ 2^{w₁}` unchanged (`fast_frame`).
* `lightFull_triple`: from a state holding the verifier's input layout `KIn` for the list graph,
  the forest graph and the list weights (below `2^{w₁}`), and the node list above `2^{w₁}`,
  `kktVerifyFast ; keepList` writes a list representing the light child
  `(B, lightB G w B (msfOf G w B S) Y)`, at cost
  `809 n' + 640 m_F + 127 Lg n' + M (240 Lg + 250) + 104 M + 221`.

**Not covered here.** Writing the layout `KIn` from the node list and the forest flags (copy and
extraction passes, the register load, `Lg` by a doubling loop) is not a verified program in this
file; `lightFull_triple` takes `KIn` as its precondition. The empty-forest case (`m_F = 0`, where
every edge is light) is excluded (`0 < m_F`, as required by `kktVerifyFast_triple`).
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### The listed forest is a forest of the list graph -/

section ForestMath

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {w : Fin m → ℝ}
  {Lb : Fin n → ℕ} {M n' : ℕ} {u v id : ℕ → ℕ} {R : ℕ → ℝ}

/-- On a represented list, the list weights are injective when the original weights are. -/
lemma Rep.weight_inj (hR : Rep G B Y w Lb M u v id R) (hw : Function.Injective w) :
    Function.Injective (fun j : Fin M => R j) := by
  intro a b h
  simp only at h
  rw [hR.wt a a.2, hR.wt b b.2] at h
  have := congrArg Fin.val (hw h)
  exact Fin.ext (hR.inj a a.2 b b.2 this)

/-- **The listed forest edges form a forest of the list graph.** -/
theorem forestIx_forest (hR : Rep G B Y w Lb M u v id R) (hLb : ∀ x, Lb x < n') (hn : 0 < n')
    (hw : Function.Injective w) {S : Finset (Fin m)} (hSY : S ⊆ Y) :
    (listG n' M hn u v).IsForest (forestIx hR (KKTRec.msfOf G w B S)) := by
  classical
  set F := KKTRec.msfOf G w B S with hF
  have hFS : F ⊆ S := filter_subset _ _
  have hFY : F ⊆ Y := hFS.trans hSY
  set A := forestIx hR F with hA
  have hind : ∀ j ∈ A, ¬(listG n' M hn u v).Joined
      (∅ ∪ A.filter fun x => (fun j : Fin M => R j) j < (fun j : Fin M => R j) x)
      ((listG n' M hn u v).ends j).1 ((listG n' M hn u v).ends j).2 := by
    intro j hj
    rw [empty_union]
    have hjF : (⟨id j, hR.idlt j j.2⟩ : Fin m) ∈ F := (mem_filter.1 hj).2
    have hmem : (⟨id j, hR.idlt j j.2⟩ : Fin m) ∈ KKTRec.lightB G w B F Y := by
      have hms := (mem_filter.1 hjF).2
      refine mem_filter.2 ⟨hFY hjF, fun hJ => hms ?_⟩
      refine Section08.joined_mono _ (union_subset_union_right ?_) hJ
      exact filter_subset_filter _ hFS
    have hl := (light_listG hR hLb hn F hFY j).2 hmem
    exact (mem_filter.1 hl).2
  have h := KKTCost.card_add_compCount_of_indep (G := listG n' M hn u v)
    (w := fun j : Fin M => R j) (hR.weight_inj hw) ∅ A.card A rfl hind
  rw [empty_union, Section08.compCount_empty] at h
  unfold Multigraph.IsForest
  simpa [Fintype.card_fin] using h

end ForestMath

/-! ### The forest as a multigraph on the labels -/

section ForestGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Connectivity through an edge map with matching ends. -/
lemma joined_map {E' : Type*} [Fintype E'] [DecidableEq E'] (G : Multigraph V E)
    (G' : Multigraph V E') (ι : E' → E) (h : ∀ j, G.ends (ι j) = G'.ends j) (S : Finset E')
    (a b : V) : G'.Joined S a b ↔ G.Joined (S.image ι) a b := by
  unfold Multigraph.Joined
  constructor
  · intro hj
    refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ hj
    obtain ⟨e, he, hxy⟩ := hxy
    exact ⟨ι e, mem_image_of_mem _ he, by rw [h]; exact hxy⟩
  · intro hj
    refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ hj
    obtain ⟨e, he, hxy⟩ := hxy
    obtain ⟨j, hj, rfl⟩ := mem_image.1 he
    exact ⟨j, hj, by rw [← h]; exact hxy⟩

/-- The component count through an edge map with matching ends. -/
lemma compCount_map {E' : Type*} [Fintype E'] [DecidableEq E'] (G : Multigraph V E)
    (G' : Multigraph V E') (ι : E' → E) (h : ∀ j, G.ends (ι j) = G'.ends j) (S : Finset E') :
    compCount G' S = compCount G (S.image ι) := by
  have hc : comp G' S = comp G (S.image ι) := by
    funext x; ext y
    simp only [comp, mem_filter, mem_univ, true_and]
    exact joined_map G G' ι h S x y
  unfold compCount comps
  rw [hc]

/-- The forest graph: the edges of `A` (enumerated in order) with the list graph's ends. -/
def forestG {M' : ℕ} (G : Multigraph V (Fin M')) (A : Finset (Fin M')) : Multigraph V (Fin A.card) where
  ends j := G.ends (A.orderEmbOfFin rfl j)
  cap _ := 0
  cap_nonneg _ := le_rfl

/-- The edge map of the forest graph. -/
def forestEmb {M' : ℕ} (A : Finset (Fin M')) : Fin A.card → Fin M' := fun j => A.orderEmbOfFin rfl j

lemma image_forestEmb {M' : ℕ} (A : Finset (Fin M')) : univ.image (forestEmb A) = A := by
  ext x
  simp only [mem_image, mem_univ, true_and, forestEmb]
  constructor
  · rintro ⟨j, rfl⟩; exact orderEmbOfFin_mem A rfl j
  · intro hx
    have : x ∈ Set.range (A.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
    exact this

/-- A forest of `G` gives a forest graph. -/
theorem forestG_forest {M' : ℕ} (G : Multigraph V (Fin M')) (A : Finset (Fin M'))
    (hA : G.IsForest A) : (forestG G A).IsForest univ := by
  unfold Multigraph.IsForest at hA ⊢
  rw [compCount_map G (forestG G A) (forestEmb A) (fun _ => rfl), image_forestEmb, card_univ,
    Fintype.card_fin]
  exact hA

end ForestGraph

/-! ### Frames for the fast verifier -/

section FastFrame

lemma kktVerifyFast_below : Below (fun r => r = 9 ∨ r = 28) KKTV.kktVerifyFast := by
  simp [Below, SafeA, KKTV.kktVerifyFast, KKTV.lightPartFast, KKTV.loopA, KKTV.bodyA, KKTV.condA,
    KKTV.restA, KKTV.loopB, KKTV.bodyB, KKTV.at', KKTV.base,
    RootF.rootForest, CCLin.setup, CCLin.initLoopL, CCLin.initBody,
    CCLin.buildLoop, CCLin.buildBody, RootF.dfsLoopR, RootF.bodyR, RootF.preX, RootF.busyX,
    RootF.idleX, RootF.scanX, RootF.pushX, RootF.openX, CCLin.dfsBody, CCLin.busyS, CCLin.idleS,
    CCLin.scanS, CCLin.popS, CCLin.pushS, CCLin.openS,
    PathMin.pmAll, PathMin.tbuild, PathMin.pmLoop, PathMin.pmBody, PathMin.pmQ, PathMin.liftAcc,
    PathMin.accBody, PathMin.tbBody, PathMin.ubBase, PathMin.mnBase, PathMin.ubRec, PathMin.mnRec,
    OffLCA.build, OffLCA.buildBody, OffLCA.lcaB, OffLCA.lift, OffLCA.liftBody, OffLCA.meetB,
    OffLCA.meetBody, OffLCA.finB]

variable {w₀ w₁ w n M mF B Z Lg : ℕ} {p : Program} {ω : ℕ → Bool}
  {G : Multigraph (Fin n) (Fin M)} {GF : Multigraph (Fin n) (Fin mF)} {ι : Fin mF → Fin M}

/-- **The fast verifier with a frame.** Run at word size `w₁ ≤ w`, `kktVerifyFast` writes the
light flags and leaves every memory cell at an address `≥ 2^{w₁}` unchanged. -/
theorem fast_frame (wt : Fin M → ℝ) (h01 : w₀ ≤ w₁) (h1 : w₁ ≤ w) (hn : 0 < n) (hmF : 0 < mF)
    (hLg : n ≤ 2 ^ Lg) (hZL : 4 * n + 2 * (Lg * n) ≤ Z) (hLgw : Lg < 2 ^ w₁)
    (hF : GF.IsForest univ) (hι : ∀ j, G.ends (ι j) = GF.ends j) (hBm : 2 * mF + 4 * n ≤ B)
    (hW0 : B + 3 * n + 2 * mF + 2 < 2 ^ w₀) (hZ : 2 ^ w₀ ≤ Z)
    (hZw : Z + 3 * M + mF + 3 * n + 2 < 2 ^ w₁) (S : State) :
    Triple w p ω (fun st => st = S ∧ KKTV.KIn n M mF B Z G GF ι wt S ∧ S.regs 28 = Lg ∧
        S.regs 9 < 2 ^ w₁) KKTV.kktVerifyFast
      (fun o st => o = .normal ∧
        (∀ i : Fin M, st.mem (Z + 2 * M + i) = Light.ind (i ∈ lightFor G (univ.image ι) univ wt)) ∧
        ∀ x, 2 ^ w₁ ≤ x → st.mem x = S.mem x)
      (809 * n + 640 * mF + 127 * (Lg * n) + M * (240 * Lg + 250) + 200) := by
  rintro st ⟨rfl, hK, h28, h9⟩
  obtain ⟨N, o, st', c, he, ⟨ho, hfl⟩, hc⟩ :=
    KKTV.kktVerifyFast_triple (w := w₁) (p := p) (ω := ω) wt h01 hn hmF hLg hZL hLgw hF hι hBm
      hW0 hZ hZw st ⟨hK, h28⟩
  refine ⟨N, o, st', c, exec_widen h1 N _ _ _ he, ⟨ho, hfl, ?_⟩, hc⟩
  refine (below_frame (fun r => r = 9 ∨ r = 28) N _ _ _ _ _ he kktVerifyFast_below ?_).2
  rintro r (rfl | rfl)
  · exact h9
  · rw [h28]; exact hLgw

end FastFrame

/-! ### The verifier followed by the keep pass -/

section LightFull

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma listG_congr {n' M : ℕ} (hn : 0 < n') {u v u' v' : ℕ → ℕ} (hu : ∀ j < M, u j = u' j)
    (hv : ∀ j < M, v j = v' j) : listG n' M hn u v = listG n' M hn u' v' := by
  unfold listG
  congr 1
  funext j
  exact Prod.ext (Fin.ext (by simp [hu j j.2])) (Fin.ext (by simp [hv j j.2]))

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {wt : Fin m → ℝ}
  {Lb : Fin n → ℕ} {n' : ℕ}

/-- **The light child from the fast verifier.** From a state `S0` holding

* the node list at `L` (length `M`) representing `(B, Y)`, with list weights `R` (`R j` is the
  weight of the listed original edge), at addresses `≥ 2^{w₁}`;
* the fast verifier's input layout `KIn` for the list graph, the forest graph of the listed edges
  of `F = msfOf G wt B S` (`S ⊆ Y`), its edge map and the weights `R` (all below `2^{w₁}`),
  `Lg` in register `28`;

the program `kktVerifyFast ; keepList L (Z + 2M) 50 O M` (with `O ≥ 2^{w₁}`) halts normally with a
list at `O` representing `(B, lightB G wt B F Y)` (length in register `57`). -/
theorem lightFull_triple {w₀ w₁ L O M B0 Z Lg : ℕ} (S0 : State) (hn : 0 < n')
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
        RepL G B (KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y) Lb (listAt st.mem O (st.regs 57)))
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
  have h1' := fast_frame (p := p) (ω := ω) (G := G') (GF := forestG G' A) (ι := forestEmb A) (fun j : Fin M => R j) h01 h1 hn hpos hLg hZL hLgw hGF
    (fun _ => rfl) hBm hW0 hZ (by simpa using hZw) S0
  rw [image_forestEmb] at h1'
  refine triple_seq (M := fun st => (∀ i : Fin M, st.mem (Z + 2 * M + i) =
      Light.ind (i ∈ lightFor G' A univ fun j : Fin M => R j)) ∧
      ∀ x, 2 ^ w₁ ≤ x → st.mem x = S0.mem x)
    (triple_conseq h1' (fun st hst => ⟨hst, hst ▸ hKIn, hst ▸ h28, hst ▸ h9⟩)
      (fun o st ⟨ho, hfl, hfr⟩ => ⟨ho, hfl, hfr⟩) le_rfl) ?_
  intro S1 ⟨hfl, hfr⟩
  -- the list is unchanged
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
  have h2 := lightStage (p := p) (ω := ω) S1 hR1 R hwt1 hLb hn F hFY hflag hO hL dLO hK hKO
  obtain ⟨N, o, st', c, he, ⟨ho, hl, -⟩, hc⟩ := h2 S1 rfl
  exact ⟨N, o, st', c, he, ⟨ho, hl⟩, hc⟩

end LightFull

end

end ExactMinCut.Model.Programs.KKTNode

import Mathlib
import ExactMinCut.Model.Programs.KKTMachine4

/-!
# The KKT recursion on the machine, part 5: two Borůvka rounds as a selection stage

* `boruvkaSel_sdiff`: if `S ⊆ B'`, the edges of `S` never cross a component of `B'`, so
  `boruvkaSel B' Y = boruvkaSel B' (Y \ S)`. Hence `boruvka2Sel B Y = S₁ ∪ boruvkaSel (B ∪ S₁) Y`
  with `S₁ = boruvkaSel B Y` (`boruvka2Sel_eq`).
* `sel2 A0 m n Bc Z SC ℓ`: the stage. Round 1 writes `S₁` to the scratch array `SC`, then
  `B ∪ S₁` goes to slot 9 of the level, round 2 writes `boruvkaSel (B ∪ S₁) Y` to `SC + m`, and
  slot 2 receives the union. The scratch array lies above every level (`SC = RA A0 m (D + 1)`),
  outside what `SelOK` must keep.
* `sel2_ok`: **`sel2` satisfies `SelOK` with `bsel = boruvka2Sel`.** With `node_ok`, the machine
  KKT recursion with two Borůvka rounds per level returns `msfOf B Y` for every bit stream
  (`kkt_machine_boruvka`).
-/

namespace ExactMinCut.Model.Programs.KKTMachine

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.Boruvka (EU EV EU_fin EV_fin EU_lt EV_lt W)

noncomputable section

/-! ### Mathematics -/

section Math

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Multigraph V E} {w : E → ℝ}

lemma not_crosses_of_mem {B' : Finset E} {f : E} (hf : f ∈ B') (x : V) :
    ¬G.Crosses (comp G B' x) f := by
  classical
  intro hc
  unfold Multigraph.Crosses at hc
  apply hc
  simp only [comp, mem_filter, mem_univ, true_and]
  exact propext ⟨fun h => Relation.ReflTransGen.tail h ⟨f, hf, Or.inl rfl⟩,
    fun h => Relation.ReflTransGen.tail h ⟨f, hf, Or.inr rfl⟩⟩

lemma boruvkaSel_sdiff {B' S Y : Finset E} (hS : S ⊆ B') :
    KKTRec.boruvkaSel G w B' Y = KKTRec.boruvkaSel G w B' (Y \ S) := by
  classical
  ext e
  unfold KKTRec.boruvkaSel
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hY, v, hc, hmax⟩
    refine ⟨⟨hY, fun heS => not_crosses_of_mem (hS heS) v hc⟩, v, hc, fun f hf hfc => ?_⟩
    exact hmax f hf.1 hfc
  · rintro ⟨⟨hY, -⟩, v, hc, hmax⟩
    refine ⟨hY, v, hc, fun f hf hfc => hmax f ⟨hf, fun hfS => ?_⟩ hfc⟩
    exact not_crosses_of_mem (hS hfS) v hfc

lemma boruvka2Sel_eq (B Y : Finset E) :
    KKTRec.boruvka2Sel G w B Y = KKTRec.boruvkaSel G w B Y ∪
      KKTRec.boruvkaSel G w (B ∪ KKTRec.boruvkaSel G w B Y) Y := by
  unfold KKTRec.boruvka2Sel
  rw [← boruvkaSel_sdiff (subset_union_right)]

end Math

/-! ### The stage -/

/-- **Two Borůvka rounds** at level `ℓ`, with scratch at `SC, …, SC + 2m − 1`. -/
def sel2 (A0 m n Bc Z SC : ℕ) (ℓ : ℕ) : Stmt :=
  .seq (bsel1 n m Bc Z SC (sl A0 m ℓ 0) (sl A0 m ℓ 1)) <|
  .seq (mapProg .or m (sl A0 m ℓ 0) SC (sl A0 m ℓ 9)) <|
  .seq (bsel1 n m Bc Z (SC + m) (sl A0 m ℓ 9) (sl A0 m ℓ 1)) <|
  mapProg .or m SC (SC + m) (sl A0 m ℓ 2)

/-- The cost of the stage. -/
def sel2C (n m : ℕ) : ℕ := 2 * b1Cost n m + 2 * mapC m + 3

section Stage

variable {w₀ w : ℕ} {p : Program} {n m Bc Z A0 D : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ}

/-- **Two Borůvka rounds satisfy the selection interface.** -/
theorem sel2_ok (hR : RLay w₀ w n m Bc Z A0 D) (hm : 0 < m)
    (hSC : RA A0 m (D + 1) + 2 * m + 2 < 2 ^ w) :
    SelOK w₀ w p G R Z A0 D (sel2 A0 m n Bc Z (RA A0 m (D + 1))) (sel2C n m)
      (KKTRec.boruvka2Sel G (W R)) := by
  classical
  intro ℓ hℓ ω S0 B Y _ hI
  have hle := hR.hle; have hBm := hR.hBm; have hW0 := hR.hW0; have hZ := hR.hZ
  have hZA := hR.hZA; have hTop := hR.hTop
  set SC := RA A0 m (D + 1) with hSCd
  set a := RA A0 m ℓ with ha
  have htop : a + 10 * m ≤ SC := by
    rw [ha, hSCd, ← RA_succ]; exact RA_mono A0 m (by omega)
  have hA0 : A0 ≤ a := A0_le_RA A0 m ℓ
  have hp : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hle
  have hw1 : 1 < 2 ^ w := by omega
  have s0 : sl A0 m ℓ 0 = a := by simp [sl, ← ha]
  have s1 : sl A0 m ℓ 1 = a + m := by simp [sl, ← ha]
  have s2 : sl A0 m ℓ 2 = a + 2 * m := by simp [sl, ← ha]
  have s3 : sl A0 m ℓ 3 = a + 3 * m := by simp [sl, ← ha]
  have s9 : sl A0 m ℓ 9 = a + 9 * m := by simp [sl, ← ha]
  -- round 1
  have L1 : JLay w₀ w n m Bc Z SC (sl A0 m ℓ 0) (sl A0 m ℓ 0) (sl A0 m ℓ 1) := by
    rw [s0, s1]
    exact ⟨hle, hBm, hW0, hZ, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by unfold Disj; omega, by unfold Disj; omega,
      by unfold Disj; omega, by unfold Disj; omega⟩
  have I1 : JIn G R B B Y Z (sl A0 m ℓ 0) (sl A0 m ℓ 0) (sl A0 m ℓ 1) S0 :=
    ⟨hI.edges, hI.wts, hI.fB, hI.fB, hI.fY⟩
  set S1 := KKTRec.boruvkaSel G (W R) B Y with hS1
  set S2 := KKTRec.boruvkaSel G (W R) (B ∪ S1) Y with hS2
  refine triple_cost_mono (triple_seq (B₂ := mapC m + (b1Cost n m + mapC m + 1) + 1)
    (bsel1_triple (p := p) (ω := ω) L1 hm S0 I1) ?_) ?_
  rotate_left
  · simp only [sel2C]; omega
  refine Boruvka.lift fun st1 h1 => ?_
  have hf1 := h1.1; have hk1 := h1.2.1; have hr1 := h1.2.2
  -- union into slot 9
  have fB1 : FlagsAt (sl A0 m ℓ 0) B st1.mem :=
    fun k => by have := k.2; rw [hk1 _ (by omega) (by left; omega)]; exact hI.fB k
  have fY1 : FlagsAt (sl A0 m ℓ 1) Y st1.mem :=
    fun k => by have := k.2; rw [hk1 _ (by omega) (by left; omega)]; exact hI.fY k
  have hU := mapProg_triple (op := .or) (p := p) (ω := ω) (m := m) (A := sl A0 m ℓ 0) (Bb := SC)
    (O := sl A0 m ℓ 9) st1 (by omega) (by omega) (by omega) (by unfold Disj; omega)
    (by unfold Disj; omega) (or_lt fB1 hf1 hw1)
  refine triple_seq (B₂ := b1Cost n m + mapC m + 1) hU ?_
  refine Boruvka.lift fun st2 h2 => ?_
  have hu2 := h2.1; have hk2 := h2.2.1; have hr2 := h2.2.2.1
  have fBS : FlagsAt (sl A0 m ℓ 9) (B ∪ S1) st2.mem := flags_union fB1 hf1 hu2
  have fY2 : FlagsAt (sl A0 m ℓ 1) Y st2.mem :=
    fun k => by have := k.2; rw [hk2 _ (by left; omega)]; exact fY1 k
  have fS1 : FlagsAt SC S1 st2.mem :=
    fun k => by have := k.2; rw [hk2 _ (by right; omega)]; exact hf1 k
  -- round 2
  have L2 : JLay w₀ w n m Bc Z (SC + m) (sl A0 m ℓ 9) (sl A0 m ℓ 9) (sl A0 m ℓ 1) := by
    rw [s9, s1]
    exact ⟨hle, hBm, hW0, hZ, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by unfold Disj; omega, by unfold Disj; omega,
      by unfold Disj; omega, by unfold Disj; omega⟩
  have hed2 : ∀ k < m, st2.mem (Z + 2 * k) = EU G k ∧ st2.mem (Z + 2 * k + 1) = EV G k := by
    intro k hk
    obtain ⟨e1, e2⟩ := hI.edges k hk
    refine ⟨?_, ?_⟩
    · rw [hk2 _ (by left; omega), hk1 _ (by omega) (by left; omega)]; exact e1
    · rw [hk2 _ (by left; omega), hk1 _ (by omega) (by left; omega)]; exact e2
  have I2 : JIn G R (B ∪ S1) (B ∪ S1) Y Z (sl A0 m ℓ 9) (sl A0 m ℓ 9) (sl A0 m ℓ 1) st2 :=
    ⟨hed2, fun k hk => by rw [hr2, hr1]; exact hI.wts k hk, fBS, fBS, fY2⟩
  refine triple_seq (B₂ := mapC m) (bsel1_triple (p := p) (ω := ω) L2 hm st2 I2) ?_
  refine Boruvka.lift fun st3 h3 => ?_
  have hf3 := h3.1; have hk3 := h3.2.1; have hr3 := h3.2.2
  have fS1' : FlagsAt SC S1 st3.mem :=
    fun k => by have := k.2; rw [hk3 _ (by omega) (by left; omega)]; exact fS1 k
  -- final union into slot 2
  refine triple_conseq (mapProg_triple (op := .or) (p := p) (ω := ω) (m := m) (A := SC)
    (Bb := SC + m) (O := sl A0 m ℓ 2) st3 (by omega) (by omega) (by omega)
    (by unfold Disj; omega) (by unfold Disj; omega) (or_lt fS1' hf3 hw1))
    (fun x hx => hx) ?_ le_rfl
  rintro o st4 ⟨ho, hu4, hk4, hr4, -⟩
  refine ⟨ho, ?_, ?_, by rw [hr4, hr3, hr2, hr1]⟩
  · have := flags_union fS1' hf3 hu4
    rw [boruvka2Sel_eq]; exact this
  · intro x hx hxH hxo
    rw [s9] at hxH
    rw [s2, s3] at hxo
    rw [hk4 _ (by omega), hk3 _ hx (by left; omega), hk2 _ (by omega),
      hk1 _ hx (by left; omega)]

/-- With distinct weights, two Borůvka rounds select only forest edges. -/
lemma boruvka2_sub (hw : Function.Injective (W (m := m) R)) :
    ∀ B Y, Disjoint B Y → KKTRec.boruvka2Sel G (W R) B Y ⊆ KKTRec.msfOf G (W R) B Y :=
  fun _ _ hd => KKTRec.boruvka2Sel_subset hw hd

/-- **The machine KKT recursion with two Borůvka rounds per level** returns the maximum spanning
forest after contracting `B`, for every bit stream. -/
theorem kkt_machine_boruvka (hR : RLay w₀ w n m Bc Z A0 D) (hm : 0 < m)
    (hSC : RA A0 m (D + 1) + 2 * m + 2 < 2 ^ w) (hw : Function.Injective (W (m := m) R))
    {d ℓ : ℕ} (hℓ : ℓ + d ≤ D) (ω : ℕ → Bool) (S0 : State) {B Y : Finset (Fin m)}
    (hd : Disjoint B Y) (hI : NIn G R Z A0 ℓ B Y S0) :
    Triple w p ω (· = S0) (nodeProg (sel2 A0 m n Bc Z (RA A0 m (D + 1))) n m Bc Z A0 ℓ d)
      (NPost w₀ G R A0 ℓ B Y S0) (nodeCost (sel2C n m) n m d) :=
  node_ok hR hw (sel2_ok hR hm hSC) (boruvka2_sub hw) d ℓ hℓ ω S0 B Y hd hI

/-- The output equals the mathematical KKT recursion with two Borůvka rounds per level. -/
theorem kkt_machine_boruvka_eq (hR : RLay w₀ w n m Bc Z A0 D) (hm : 0 < m)
    (hSC : RA A0 m (D + 1) + 2 * m + 2 < 2 ^ w) (hw : Function.Injective (W (m := m) R))
    {d ℓ : ℕ} (hℓ : ℓ + d ≤ D) (ω : ℕ → Bool) (S0 : State) {B Y : Finset (Fin m)}
    (hd : Disjoint B Y) (hI : NIn G R Z A0 ℓ B Y S0) (q : List Bool)
    (c : List Bool → Fin m → Bool) :
    Triple w p ω (· = S0) (nodeProg (sel2 A0 m n Bc Z (RA A0 m (D + 1))) n m Bc Z A0 ℓ d)
      (fun o st => o = .normal ∧
        FlagsAt (sl A0 m ℓ 8) (KKTRec.kkt G (W R) (KKTRec.boruvka2Sel G (W R)) d q c B Y) st.mem)
      (nodeCost (sel2C n m) n m d) :=
  node_eq_kkt hR hw (sel2_ok hR hm hSC) (boruvka2_sub hw) hℓ ω S0 hd hI q c

end Stage

end

end ExactMinCut.Model.Programs.KKTMachine

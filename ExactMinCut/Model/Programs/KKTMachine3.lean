import Mathlib
import ExactMinCut.Model.Programs.KKTMachine2

/-!
# The KKT recursion on the machine, part 3: the recursive program and its correctness

`nodeProg sel … ℓ d` is the KKT recursion with depth budget `d`, run at level `ℓ` of a memory
layout with one region of `10 m` words per level (`RA A0 m ℓ`, slots `sl A0 m ℓ i`). From the flags
of `B` (contracted edges) and `Y` (remaining edges) in slots `0, 1` of its region, a node:

1. runs the selection stage `sel ℓ`, writing `B' = bsel B Y` into slot `2`;
2. writes `B₁ = B ∪ B'` (slot `3`) and `Y₁ = Y \ B'` (slot `4`);
3. samples `S ⊆ Y₁` with one fair bit per edge (slot `5`);
4. recurses on `(B₁, S)` one level down and copies the returned forest `F` into slot `6`;
5. writes the light edges `L = lightB B₁ F Y₁` (slot `7`) with the primitive `jtProg`;
6. recurses on `(B₁, L)` and writes `B' ∪` (the result) into slot `8`.

At budget `0` it writes `msfOf B Y` directly with `jtProg`.

**Main result (`node_ok`).** If the selection stage writes some `bsel B Y ⊆ msfOf B Y` (and keeps
everything else of its region), then for **every bit stream** the node halts with exactly
`msfOf B Y` in slot `8`, keeps all memory of the lower levels and all real memory, within
`nodeCost` operations. Correctness holds for whatever bits are read (`kkt_step`). With `B = ∅` and
distinct weights the result is the maximum spanning tree (`top_maxST`).

`emptySel` (the stage writing `∅`) satisfies the hypothesis (`emptySel_ok`); a stage computing two
Borůvka rounds is what the cost analysis of `Graph/KKTCost.lean` assumes and is not provided here.

**Cost (honest scope).** The proved bound is deterministic: `nodeCost d ≤ 2^{d+1}·K` with
`K = selC + 9·mapC m + jCost n m + 12` (`nodeCost_le`), i.e. `O(2^d · m (n + m))`. This is **not**
the expected `O((m + n) log n)` of KKT: the light filter used is the brute-force primitive `jtProg`
(not `PathMin.kktVerifyFast`), the selection stage is abstract, and the machine's coins are not
identified with the coin tree of `KKTCost.workT`, so `kkt_expected_work` is not transferred.
-/

namespace ExactMinCut.Model.Programs.KKTMachine

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.Boruvka (EU EV W)

noncomputable section

/-- The base of the region of level `ℓ`. -/
def RA (A0 m ℓ : ℕ) : ℕ := A0 + ℓ * (10 * m)

/-- Slot `i` of level `ℓ`. -/
def sl (A0 m ℓ i : ℕ) : ℕ := RA A0 m ℓ + i * m

lemma RA_succ (A0 m ℓ : ℕ) : RA A0 m (ℓ + 1) = RA A0 m ℓ + 10 * m := by unfold RA; ring

lemma RA_mono (A0 m : ℕ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : RA A0 m ℓ ≤ RA A0 m ℓ' := by
  unfold RA; have := Nat.mul_le_mul_right (10 * m) h; omega

lemma A0_le_RA (A0 m ℓ : ℕ) : A0 ≤ RA A0 m ℓ := by unfold RA; omega

/-- Copy an array. -/
def cpProg (m A O : ℕ) : Stmt := mapProg .or m A A O

/-- **The KKT recursion on the machine.** -/
def nodeProg (sel : ℕ → Stmt) (n m Bc Z A0 : ℕ) : ℕ → ℕ → Stmt
  | ℓ, 0 => jtProg n m Bc Z (sl A0 m ℓ 8) (sl A0 m ℓ 0) (sl A0 m ℓ 1) (sl A0 m ℓ 1)
  | ℓ, d + 1 =>
    .seq (sel ℓ) <|
    .seq (mapProg .or m (sl A0 m ℓ 0) (sl A0 m ℓ 2) (sl A0 m ℓ 3)) <|
    .seq (mapProg .lt m (sl A0 m ℓ 2) (sl A0 m ℓ 1) (sl A0 m ℓ 4)) <|
    .seq (sampProg m (sl A0 m ℓ 4) (sl A0 m ℓ 5)) <|
    .seq (cpProg m (sl A0 m ℓ 3) (sl A0 m (ℓ + 1) 0)) <|
    .seq (cpProg m (sl A0 m ℓ 5) (sl A0 m (ℓ + 1) 1)) <|
    .seq (nodeProg sel n m Bc Z A0 (ℓ + 1) d) <|
    .seq (cpProg m (sl A0 m (ℓ + 1) 8) (sl A0 m ℓ 6)) <|
    .seq (jtProg n m Bc Z (sl A0 m ℓ 7) (sl A0 m ℓ 3) (sl A0 m ℓ 6) (sl A0 m ℓ 4)) <|
    .seq (cpProg m (sl A0 m ℓ 3) (sl A0 m (ℓ + 1) 0)) <|
    .seq (cpProg m (sl A0 m ℓ 7) (sl A0 m (ℓ + 1) 1)) <|
    .seq (nodeProg sel n m Bc Z A0 (ℓ + 1) d) <|
    mapProg .or m (sl A0 m ℓ 2) (sl A0 m (ℓ + 1) 8) (sl A0 m ℓ 8)

/-- The cost bound of a node. -/
def nodeCost (selC n m : ℕ) : ℕ → ℕ
  | 0 => jCost n m
  | d + 1 => selC + 9 * mapC m + jCost n m + 2 * nodeCost selC n m d + 12

/-- The cost at most doubles per level:
`nodeCost d + K ≤ 2^{d+1} K` with `K = selC + 9 mapC + jCost + 12`. -/
lemma nodeCost_le (selC n m : ℕ) (d : ℕ) :
    nodeCost selC n m d + (selC + 9 * mapC m + jCost n m + 12) ≤
      2 ^ (d + 1) * (selC + 9 * mapC m + jCost n m + 12) := by
  induction d with
  | zero => simp [nodeCost]; omega
  | succ d ih =>
    simp only [nodeCost, pow_succ] at ih ⊢
    nlinarith

/-- The layout of the recursion: the levels `0, …, D` lie above the edge array. -/
structure RLay (w₀ w n m Bc Z A0 D : ℕ) : Prop where
  hle : w₀ ≤ w
  hBm : 2 * m ≤ Bc
  hW0 : Bc + 3 * n + 2 * m + 2 < 2 ^ w₀
  hZ : 2 ^ w₀ ≤ Z
  hZA : Z + 2 * m ≤ A0
  hTop : RA A0 m (D + 1) + 2 < 2 ^ w

/-- The inputs of a node at level `ℓ`. -/
structure NIn {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (Z A0 ℓ : ℕ)
    (B Y : Finset (Fin m)) (S0 : State) : Prop where
  edges : ∀ k < m, S0.mem (Z + 2 * k) = EU G k ∧ S0.mem (Z + 2 * k + 1) = EV G k
  wts : ∀ k < m, S0.rmem k = R k
  fB : FlagsAt (sl A0 m ℓ 0) B S0.mem
  fY : FlagsAt (sl A0 m ℓ 1) Y S0.mem

section Frame

variable {w₀ m : ℕ}

/-- A stage keeps the words in `[2^{w₀}, H)` outside `[lo, hi)`. -/
def Pres (w₀ H lo hi : ℕ) (S st : State) : Prop :=
  ∀ x, 2 ^ w₀ ≤ x → x < H → (x < lo ∨ hi ≤ x) → st.mem x = S.mem x

lemma flags_keep {H lo hi F : ℕ} {X : Finset (Fin m)} {S st : State} (hP : Pres w₀ H lo hi S st)
    (hF : FlagsAt F X S.mem) (h0 : 2 ^ w₀ ≤ F) (h1 : F + m ≤ H) (h2 : F + m ≤ lo ∨ hi ≤ F) :
    FlagsAt F X st.mem := by
  intro k; have := k.2; rw [hP _ (by omega) (by omega) (by omega)]; exact hF k

lemma base_keep {H lo hi a : ℕ} {S S0 st : State} (hP : Pres w₀ H lo hi S st)
    (hS : ∀ x, 2 ^ w₀ ≤ x → x < a → S.mem x = S0.mem x) (h1 : a ≤ H) (h2 : a ≤ lo) :
    ∀ x, 2 ^ w₀ ≤ x → x < a → st.mem x = S0.mem x := by
  intro x hx hxa; rw [hP _ hx (by omega) (by omega)]; exact hS x hx hxa

lemma pres_all {H O : ℕ} {S st : State} (h : ∀ x, (x < O ∨ O + m ≤ x) → st.mem x = S.mem x) :
    Pres w₀ H O (O + m) S st := fun x _ _ hx => h x hx

lemma pres_jt {H O : ℕ} {S st : State}
    (h : ∀ x, 2 ^ w₀ ≤ x → (x < O ∨ O + m ≤ x) → st.mem x = S.mem x) :
    Pres w₀ H O (O + m) S st := fun x hx _ hx' => h x hx hx'

end Frame

/-- The hypothesis on a selection stage. -/
def SelOK {n m : ℕ} (w₀ w : ℕ) (p : Program) (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ)
    (Z A0 D : ℕ) (sel : ℕ → Stmt) (selC : ℕ)
    (bsel : Finset (Fin m) → Finset (Fin m) → Finset (Fin m)) : Prop :=
  ∀ ℓ ≤ D, ∀ (ω : ℕ → Bool) (S0 : State) (B Y : Finset (Fin m)), Disjoint B Y →
    NIn G R Z A0 ℓ B Y S0 →
    Triple w p ω (· = S0) (sel ℓ)
      (fun o st => o = .normal ∧ FlagsAt (sl A0 m ℓ 2) (bsel B Y) st.mem ∧
        Pres w₀ (sl A0 m ℓ 9) (sl A0 m ℓ 2) (sl A0 m ℓ 3) S0 st ∧ st.rmem = S0.rmem)
      selC

section Node

lemma lightB_sub {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {w : Fin m → ℝ}
    (B F Y : Finset (Fin m)) : KKTRec.lightB G w B F Y ⊆ Y := by
  classical
  intro x hx; unfold KKTRec.lightB at hx; exact (Finset.mem_filter.1 hx).1

variable {w₀ w : ℕ} {p : Program} {n m Bc Z A0 D : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ}

/-- The postcondition of a node. -/
def NPost (w₀ : ℕ) (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (A0 ℓ : ℕ)
    (B Y : Finset (Fin m)) (S0 : State) (o : Outcome) (st : State) : Prop :=
  o = .normal ∧ FlagsAt (sl A0 m ℓ 8) (KKTRec.msfOf G (W R) B Y) st.mem ∧
    (∀ x, 2 ^ w₀ ≤ x → x < RA A0 m ℓ → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem

/-- The base facts kept through a node. -/
def Bs (w₀ a : ℕ) (S0 st : State) : Prop :=
  (∀ x, 2 ^ w₀ ≤ x → x < a → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem

lemma bs_keep {H lo hi a : ℕ} {S S0 st : State} (hP : Pres w₀ H lo hi S st) (hB : Bs w₀ a S0 S)
    (hr : st.rmem = S.rmem) (h1 : a ≤ H) (h2 : a ≤ lo) : Bs w₀ a S0 st :=
  ⟨base_keep hP hB.1 h1 h2, hr.trans hB.2⟩

/-- The edges and weights survive through the base facts. -/
lemma nin_of {ℓ' : ℕ} {B Y : Finset (Fin m)} {S0 st : State} (hR : RLay w₀ w n m Bc Z A0 D)
    {a : ℕ} (ha : A0 ≤ a) (hI : NIn G R Z A0 ℓ' B Y S0) (hB : Bs w₀ a S0 st) {ℓ : ℕ}
    {B₁ Y₁ : Finset (Fin m)} (f0 : FlagsAt (sl A0 m ℓ 0) B₁ st.mem)
    (f1 : FlagsAt (sl A0 m ℓ 1) Y₁ st.mem) : NIn G R Z A0 ℓ B₁ Y₁ st := by
  have hZ := hR.hZ; have hZA := hR.hZA
  refine ⟨fun k hk => ?_, fun k hk => by rw [hB.2]; exact hI.wts k hk, f0, f1⟩
  obtain ⟨e1, e2⟩ := hI.edges k hk
  exact ⟨by rw [hB.1 _ (by omega) (by omega)]; exact e1,
    by rw [hB.1 _ (by omega) (by omega)]; exact e2⟩

lemma jin_of {a : ℕ} {B Y : Finset (Fin m)} {S0 st : State} (hR : RLay w₀ w n m Bc Z A0 D)
    (ha : A0 ≤ a) {ℓ' : ℕ} (hI : NIn G R Z A0 ℓ' B Y S0) (hB : Bs w₀ a S0 st)
    {BF PF YF : ℕ} {B₁ P₁ Y₁ : Finset (Fin m)} (fb : FlagsAt BF B₁ st.mem)
    (fp : FlagsAt PF P₁ st.mem) (fy : FlagsAt YF Y₁ st.mem) :
    JIn G R B₁ P₁ Y₁ Z BF PF YF st := by
  have hZ := hR.hZ; have hZA := hR.hZA
  refine ⟨fun k hk => ?_, fun k hk => by rw [hB.2]; exact hI.wts k hk, fb, fp, fy⟩
  obtain ⟨e1, e2⟩ := hI.edges k hk
  exact ⟨by rw [hB.1 _ (by omega) (by omega)]; exact e1,
    by rw [hB.1 _ (by omega) (by omega)]; exact e2⟩

/-- **Correctness of the machine KKT recursion.** -/
theorem node_ok (hR : RLay w₀ w n m Bc Z A0 D) (hw : Function.Injective (W (m := m) R))
    {sel : ℕ → Stmt} {selC : ℕ} {bsel : Finset (Fin m) → Finset (Fin m) → Finset (Fin m)}
    (hS : SelOK w₀ w p G R Z A0 D sel selC bsel)
    (hsel : ∀ B Y, Disjoint B Y → bsel B Y ⊆ KKTRec.msfOf G (W R) B Y) :
    ∀ d ℓ, ℓ + d ≤ D → ∀ (ω : ℕ → Bool) (S0 : State) (B Y : Finset (Fin m)), Disjoint B Y →
      NIn G R Z A0 ℓ B Y S0 →
      Triple w p ω (· = S0) (nodeProg sel n m Bc Z A0 ℓ d) (NPost w₀ G R A0 ℓ B Y S0)
        (nodeCost selC n m d) := by
  have hle := hR.hle; have hBm := hR.hBm; have hW0 := hR.hW0; have hZ := hR.hZ
  have hZA := hR.hZA; have hTop := hR.hTop
  have hp : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hle
  have hw1 : 1 < 2 ^ w := by omega
  intro d
  induction d with
  | zero =>
    intro ℓ hℓ ω S0 B Y _ hI
    set a := RA A0 m ℓ with ha
    have hA0 : A0 ≤ a := A0_le_RA A0 m ℓ
    have htop : a + 10 * m ≤ RA A0 m (D + 1) := by
      rw [ha, ← RA_succ]; exact RA_mono A0 m (by omega)
    have hJ : JLay w₀ w n m Bc Z (sl A0 m ℓ 8) (sl A0 m ℓ 0) (sl A0 m ℓ 1) (sl A0 m ℓ 1) := by
      simp only [sl, ← ha]
      refine ⟨hle, hBm, hW0, hZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try unfold Disj) <;> omega
    refine triple_conseq (jtProg_triple (p := p) (ω := ω) hJ S0
      ⟨hI.edges, hI.wts, hI.fB, hI.fY, hI.fY⟩) (fun _ h => h) ?_ (by simp [nodeCost])
    rintro o st ⟨ho, hf, hfr, hr⟩
    refine ⟨ho, hf, fun x hx hxa => hfr x hx (Or.inl (by simp only [sl, ← ha]; omega)), hr⟩
  | succ d ih =>
    intro ℓ hℓ ω S0 B Y hd hI
    set a := RA A0 m ℓ with ha
    have hA0 : A0 ≤ a := A0_le_RA A0 m ℓ
    have ha' : RA A0 m (ℓ + 1) = a + 10 * m := RA_succ A0 m ℓ
    have htop : a + 20 * m ≤ RA A0 m (D + 1) := by
      have := RA_mono A0 m (show ℓ + 2 ≤ D + 1 by omega)
      rw [show ℓ + 2 = ℓ + 1 + 1 by ring, RA_succ, ha'] at this; omega
    have s_eq : ∀ i, sl A0 m ℓ i = a + i * m := fun i => rfl
    have c_eq : ∀ i, sl A0 m (ℓ + 1) i = a + 10 * m + i * m := fun i => by
      simp only [sl, ha']
    -- the sets
    set B' := bsel B Y with hB'
    set B₁ := B ∪ B' with hB₁
    set Y₁ := Y \ B' with hY₁
    have hd₁ : Disjoint B₁ Y₁ := disj_step hd
    have hfm : ∀ i, i < 10 → sl A0 m ℓ i + m ≤ a + 10 * m := fun i hi => by
      rw [s_eq]; have := Nat.mul_le_mul_right m (show i + 1 ≤ 10 by omega); nlinarith
    -- frequently used address facts
    have b0 : ∀ i, 2 ^ w₀ ≤ sl A0 m ℓ i := fun i => by rw [s_eq]; omega
    have c0 : ∀ i, 2 ^ w₀ ≤ sl A0 m (ℓ + 1) i := fun i => by rw [c_eq]; omega
    -- the stage predicates
    let F := fun (i : ℕ) (X : Finset (Fin m)) (st : State) => FlagsAt (sl A0 m ℓ i) X st.mem
    let C := fun (i : ℕ) (X : Finset (Fin m)) (st : State) => FlagsAt (sl A0 m (ℓ + 1) i) X st.mem
    let Lt := fun (Sm : Finset (Fin m)) =>
      KKTRec.lightB G (W R) B₁ (KKTRec.msfOf G (W R) B₁ Sm) Y₁
    let P2 := fun st => Bs w₀ a S0 st ∧ F 0 B st ∧ F 1 Y st ∧ F 2 B' st
    let P3 := fun st => Bs w₀ a S0 st ∧ F 1 Y st ∧ F 2 B' st ∧ F 3 B₁ st
    let P4 := fun st => Bs w₀ a S0 st ∧ F 2 B' st ∧ F 3 B₁ st ∧ F 4 Y₁ st
    let P5 := fun st => Bs w₀ a S0 st ∧ F 2 B' st ∧ F 3 B₁ st ∧ F 4 Y₁ st ∧
      ∃ Sm ⊆ Y₁, F 5 Sm st
    let P6 := fun st => Bs w₀ a S0 st ∧ F 2 B' st ∧ F 3 B₁ st ∧ F 4 Y₁ st ∧
      ∃ Sm ⊆ Y₁, F 5 Sm st ∧ C 0 B₁ st
    let P7 := fun st => Bs w₀ a S0 st ∧ F 2 B' st ∧ F 3 B₁ st ∧ F 4 Y₁ st ∧
      ∃ Sm ⊆ Y₁, C 0 B₁ st ∧ C 1 Sm st
    let P8 := fun st => Bs w₀ a S0 st ∧ F 2 B' st ∧ F 3 B₁ st ∧ F 4 Y₁ st ∧
      ∃ Sm ⊆ Y₁, C 8 (KKTRec.msfOf G (W R) B₁ Sm) st
    let P9 := fun st => Bs w₀ a S0 st ∧ F 2 B' st ∧ F 3 B₁ st ∧ F 4 Y₁ st ∧
      ∃ Sm ⊆ Y₁, F 6 (KKTRec.msfOf G (W R) B₁ Sm) st
    let P10 := fun st => Bs w₀ a S0 st ∧ F 2 B' st ∧ F 3 B₁ st ∧ ∃ Sm ⊆ Y₁, F 7 (Lt Sm) st
    let P11 := fun st => Bs w₀ a S0 st ∧ F 2 B' st ∧ ∃ Sm ⊆ Y₁, F 7 (Lt Sm) st ∧ C 0 B₁ st
    let P12 := fun st => Bs w₀ a S0 st ∧ F 2 B' st ∧ ∃ Sm ⊆ Y₁, C 0 B₁ st ∧ C 1 (Lt Sm) st
    let P13 := fun st => Bs w₀ a S0 st ∧ F 2 B' st ∧
      ∃ Sm ⊆ Y₁, C 8 (KKTRec.msfOf G (W R) B₁ (Lt Sm)) st
    -- address facts
    have sl_lt : ∀ i, i < 10 → sl A0 m ℓ i + m + 2 < 2 ^ w := fun i hi => by
      have := hfm i hi; omega
    have cl_lt : ∀ i, i < 10 → sl A0 m (ℓ + 1) i + m + 2 < 2 ^ w := fun i hi => by
      rw [c_eq]; have := Nat.mul_le_mul_right m (show i + 1 ≤ 10 by omega); nlinarith
    have dss : ∀ i j, i < j → j < 10 → Disj (sl A0 m ℓ i) m (sl A0 m ℓ j) m := fun i j hij hj => by
      left; rw [s_eq, s_eq]; have := Nat.mul_le_mul_right m (show i + 1 ≤ j by omega); nlinarith
    have dsc : ∀ i j, i < 10 → Disj (sl A0 m ℓ i) m (sl A0 m (ℓ + 1) j) m := fun i j hi => by
      left; have := hfm i hi; rw [c_eq]; omega
    have dcs : ∀ i j, j < 10 → Disj (sl A0 m (ℓ + 1) i) m (sl A0 m ℓ j) m := fun i j hj => by
      right; have := hfm j hj; rw [c_eq]; omega
    have dcc : ∀ i j, i < j → j < 10 → Disj (sl A0 m (ℓ + 1) i) m (sl A0 m (ℓ + 1) j) m :=
      fun i j hij hj => by
        left; rw [c_eq, c_eq]; have := Nat.mul_le_mul_right m (show i + 1 ≤ j by omega); nlinarith
    have dsym : ∀ {x y : ℕ}, Disj x m y m → Disj y m x m := fun h => by
      unfold Disj at h ⊢; omega
    -- keeping a region-`ℓ` flag through a stage writing `[lo, lo + m)` above it
    have kF : ∀ {S st : State} {H lo i : ℕ} {X : Finset (Fin m)},
        Pres w₀ H lo (lo + m) S st → F i X S → i < 10 → a + 10 * m ≤ H →
        sl A0 m ℓ i + m ≤ lo ∨ lo + m ≤ sl A0 m ℓ i → F i X st := by
      intro S st H lo i X hP hF hi hH hd
      exact flags_keep hP hF (b0 i) (by have := hfm i hi; omega) hd
    have kC : ∀ {S st : State} {H lo i : ℕ} {X : Finset (Fin m)},
        Pres w₀ H lo (lo + m) S st → C i X S → i < 10 → a + 20 * m ≤ H →
        sl A0 m (ℓ + 1) i + m ≤ lo ∨ lo + m ≤ sl A0 m (ℓ + 1) i → C i X st := by
      intro S st H lo i X hP hF hi hH hd
      have hc : sl A0 m (ℓ + 1) i + m ≤ a + 20 * m := by
        rw [c_eq]; have := Nat.mul_le_mul_right m (show i + 1 ≤ 10 by omega); nlinarith
      exact flags_keep hP hF (c0 i) (by omega) hd
    have kB : ∀ {S st : State} {H lo : ℕ}, Pres w₀ H lo (lo + m) S st → Bs w₀ a S0 S →
        st.rmem = S.rmem → a ≤ H → a ≤ lo → Bs w₀ a S0 st := fun hP hb hr h1 h2 =>
      bs_keep hP hb hr h1 h2
    have sge : ∀ i, a ≤ sl A0 m ℓ i := fun i => by rw [s_eq]; omega
    have cge : ∀ i, a + 10 * m ≤ sl A0 m (ℓ + 1) i := fun i => by rw [c_eq]; omega
    have sord : ∀ i j, i < j → j < 10 → sl A0 m ℓ i + m ≤ sl A0 m ℓ j := fun i j h hj => by
      have := dss i j h hj; unfold Disj at this; rcases this with h | h
      · exact h
      · rw [s_eq, s_eq] at h ⊢; have := Nat.mul_le_mul_right m (show i + 1 ≤ j by omega); nlinarith
    have scb : ∀ i j, i < 10 → sl A0 m ℓ i + m ≤ sl A0 m (ℓ + 1) j := fun i j hi => by
      have := hfm i hi; have := cge j; omega
    have cord : ∀ i j, i < j → j < 10 → sl A0 m (ℓ + 1) i + m ≤ sl A0 m (ℓ + 1) j :=
      fun i j h hj => by
        rw [c_eq, c_eq]; have := Nat.mul_le_mul_right m (show i + 1 ≤ j by omega); nlinarith
    -- Stage 1: selection
    have T1 : Triple w p ω (· = S0) (sel ℓ) (fun o st => o = .normal ∧ P2 st) selC := by
      refine triple_conseq (hS ℓ (by omega) ω S0 B Y hd hI) (fun _ h => h) ?_ le_rfl
      rintro o st ⟨ho, hf2, hP, hr⟩
      have hB0 : Bs w₀ a S0 S0 := ⟨fun _ _ _ => rfl, rfl⟩
      refine ⟨ho, bs_keep hP hB0 hr (by have := sge 9; omega) (sge 2),
        flags_keep hP hI.fB (b0 0) (by have := sord 0 9 (by norm_num) (by norm_num); omega)
          (Or.inl (sord 0 2 (by norm_num) (by norm_num))),
        flags_keep hP hI.fY (b0 1) (by have := sord 1 9 (by norm_num) (by norm_num); omega)
          (Or.inl (sord 1 2 (by norm_num) (by norm_num))), hf2⟩
    -- Stage 2: `B₁ = B ∪ B'`
    have T2 : Triple w p ω P2 (mapProg .or m (sl A0 m ℓ 0) (sl A0 m ℓ 2) (sl A0 m ℓ 3))
        (fun o st => o = .normal ∧ P3 st) (mapC m) := by
      refine Boruvka.lift fun st ⟨hb, f0, f1, f2⟩ => ?_
      refine triple_conseq (mapProg_triple (p := p) (ω := ω) st (sl_lt 3 (by norm_num))
        (by have := sl_lt 0 (by norm_num); omega) (by have := sl_lt 2 (by norm_num); omega)
        (dss 0 3 (by norm_num) (by norm_num)) (dss 2 3 (by norm_num) (by norm_num))
        (or_lt f0 f2 hw1)) (fun _ h => h) ?_ le_rfl
      rintro o st' ⟨ho, hwr, hfr, hr, -⟩
      have hP : Pres w₀ (a + 20 * m) (sl A0 m ℓ 3) (sl A0 m ℓ 3 + m) st st' := pres_all hfr
      exact ⟨ho, kB hP hb hr (by omega) (sge 3),
        kF hP f1 (by norm_num) (by omega) (Or.inl (sord 1 3 (by norm_num) (by norm_num))),
        kF hP f2 (by norm_num) (by omega) (Or.inl (sord 2 3 (by norm_num) (by norm_num))),
        flags_union f0 f2 hwr⟩
    -- Stage 3: `Y₁ = Y \ B'`
    have T3 : Triple w p ω P3 (mapProg .lt m (sl A0 m ℓ 2) (sl A0 m ℓ 1) (sl A0 m ℓ 4))
        (fun o st => o = .normal ∧ P4 st) (mapC m) := by
      refine Boruvka.lift fun st ⟨hb, f1, f2, f3⟩ => ?_
      refine triple_conseq (mapProg_triple (p := p) (ω := ω) st (sl_lt 4 (by norm_num))
        (by have := sl_lt 2 (by norm_num); omega) (by have := sl_lt 1 (by norm_num); omega)
        (dss 2 4 (by norm_num) (by norm_num)) (dss 1 4 (by norm_num) (by norm_num))
        (lt_lt f2 f1 hw1)) (fun _ h => h) ?_ le_rfl
      rintro o st' ⟨ho, hwr, hfr, hr, -⟩
      have hP : Pres w₀ (a + 20 * m) (sl A0 m ℓ 4) (sl A0 m ℓ 4 + m) st st' := pres_all hfr
      exact ⟨ho, kB hP hb hr (by omega) (sge 4),
        kF hP f2 (by norm_num) (by omega) (Or.inl (sord 2 4 (by norm_num) (by norm_num))),
        kF hP f3 (by norm_num) (by omega) (Or.inl (sord 3 4 (by norm_num) (by norm_num))),
        flags_diff f2 f1 hwr⟩
    -- Stage 4: the sample
    have T4 : Triple w p ω P4 (sampProg m (sl A0 m ℓ 4) (sl A0 m ℓ 5))
        (fun o st => o = .normal ∧ P5 st) (mapC m) := by
      refine Boruvka.lift fun st ⟨hb, f2, f3, f4⟩ => ?_
      refine triple_conseq (sampProg_triple (p := p) (ω := ω) st (sl_lt 5 (by norm_num))
        (by have := sl_lt 4 (by norm_num); omega) (dss 4 5 (by norm_num) (by norm_num))
        (flags_le f4)) (fun _ h => h) ?_ le_rfl
      rintro o st' ⟨ho, hwr, hfr, hr, -⟩
      have hP : Pres w₀ (a + 20 * m) (sl A0 m ℓ 5) (sl A0 m ℓ 5 + m) st st' := pres_all hfr
      exact ⟨ho, kB hP hb hr (by omega) (sge 5),
        kF hP f2 (by norm_num) (by omega) (Or.inl (sord 2 5 (by norm_num) (by norm_num))),
        kF hP f3 (by norm_num) (by omega) (Or.inl (sord 3 5 (by norm_num) (by norm_num))),
        kF hP f4 (by norm_num) (by omega) (Or.inl (sord 4 5 (by norm_num) (by norm_num))),
        _, filter_subset _ _, flags_sample f4 (fun j => ω (st.pos + j)) hwr⟩
    -- Stage 5: copy `B₁` down
    have T5 : Triple w p ω P5 (cpProg m (sl A0 m ℓ 3) (sl A0 m (ℓ + 1) 0))
        (fun o st => o = .normal ∧ P6 st) (mapC m) := by
      refine Boruvka.lift fun st ⟨hb, f2, f3, f4, Sm, hSm, f5⟩ => ?_
      refine triple_conseq (mapProg_triple (p := p) (ω := ω) st (cl_lt 0 (by norm_num))
        (by have := sl_lt 3 (by norm_num); omega) (by have := sl_lt 3 (by norm_num); omega)
        (dsc 3 0 (by norm_num)) (dsc 3 0 (by norm_num)) (or_lt f3 f3 hw1)) (fun _ h => h) ?_
        le_rfl
      rintro o st' ⟨ho, hwr, hfr, hr, -⟩
      have hP : Pres w₀ (a + 20 * m) (sl A0 m (ℓ + 1) 0) (sl A0 m (ℓ + 1) 0 + m) st st' :=
        pres_all hfr
      have g0 := flags_union f3 f3 hwr
      rw [union_self] at g0
      exact ⟨ho, kB hP hb hr (by omega) (by have := cge 0; omega),
        kF hP f2 (by norm_num) (by omega) (Or.inl (scb 2 0 (by norm_num))),
        kF hP f3 (by norm_num) (by omega) (Or.inl (scb 3 0 (by norm_num))),
        kF hP f4 (by norm_num) (by omega) (Or.inl (scb 4 0 (by norm_num))),
        Sm, hSm, kF hP f5 (by norm_num) (by omega) (Or.inl (scb 5 0 (by norm_num))), g0⟩
    -- Stage 6: copy the sample down
    have T6 : Triple w p ω P6 (cpProg m (sl A0 m ℓ 5) (sl A0 m (ℓ + 1) 1))
        (fun o st => o = .normal ∧ P7 st) (mapC m) := by
      refine Boruvka.lift fun st ⟨hb, f2, f3, f4, Sm, hSm, f5, g0⟩ => ?_
      refine triple_conseq (mapProg_triple (p := p) (ω := ω) st (cl_lt 1 (by norm_num))
        (by have := sl_lt 5 (by norm_num); omega) (by have := sl_lt 5 (by norm_num); omega)
        (dsc 5 1 (by norm_num)) (dsc 5 1 (by norm_num)) (or_lt f5 f5 hw1)) (fun _ h => h) ?_
        le_rfl
      rintro o st' ⟨ho, hwr, hfr, hr, -⟩
      have hP : Pres w₀ (a + 20 * m) (sl A0 m (ℓ + 1) 1) (sl A0 m (ℓ + 1) 1 + m) st st' :=
        pres_all hfr
      have g1 := flags_union f5 f5 hwr
      rw [union_self] at g1
      exact ⟨ho, kB hP hb hr (by omega) (by have := cge 1; omega),
        kF hP f2 (by norm_num) (by omega) (Or.inl (scb 2 1 (by norm_num))),
        kF hP f3 (by norm_num) (by omega) (Or.inl (scb 3 1 (by norm_num))),
        kF hP f4 (by norm_num) (by omega) (Or.inl (scb 4 1 (by norm_num))),
        Sm, hSm, kC hP g0 (by norm_num) le_rfl (Or.inl (cord 0 1 (by norm_num) (by norm_num))),
        g1⟩
    -- the child keeps everything below its region
    have childP : ∀ {st st' : State}, (∀ x, 2 ^ w₀ ≤ x → x < RA A0 m (ℓ + 1) →
        st'.mem x = st.mem x) → Pres w₀ (a + 10 * m) (a + 10 * m) (a + 10 * m + m) st st' :=
      fun hfr x hx hxH _ => hfr x hx (by rw [ha']; exact hxH)
    -- Stage 7: recursion on the sample
    have T7 : Triple w p ω P7 (nodeProg sel n m Bc Z A0 (ℓ + 1) d)
        (fun o st => o = .normal ∧ P8 st) (nodeCost selC n m d) := by
      refine Boruvka.lift fun st ⟨hb, f2, f3, f4, Sm, hSm, g0, g1⟩ => ?_
      refine triple_conseq (ih (ℓ + 1) (by omega) ω st B₁ Sm (disjoint_of_subset_right hSm hd₁)
        (nin_of hR hA0 hI hb g0 g1)) (fun _ h => h) ?_ le_rfl
      rintro o st' ⟨ho, g8, hfr, hr⟩
      have hP := childP hfr
      exact ⟨ho, kB hP hb hr (by omega) (by omega),
        kF hP f2 (by norm_num) le_rfl (Or.inl (hfm 2 (by norm_num))),
        kF hP f3 (by norm_num) le_rfl (Or.inl (hfm 3 (by norm_num))),
        kF hP f4 (by norm_num) le_rfl (Or.inl (hfm 4 (by norm_num))), Sm, hSm, g8⟩
    -- Stage 8: copy the forest up
    have T8 : Triple w p ω P8 (cpProg m (sl A0 m (ℓ + 1) 8) (sl A0 m ℓ 6))
        (fun o st => o = .normal ∧ P9 st) (mapC m) := by
      refine Boruvka.lift fun st ⟨hb, f2, f3, f4, Sm, hSm, g8⟩ => ?_
      refine triple_conseq (mapProg_triple (p := p) (ω := ω) st (sl_lt 6 (by norm_num))
        (by have := cl_lt 8 (by norm_num); omega) (by have := cl_lt 8 (by norm_num); omega)
        (dcs 8 6 (by norm_num)) (dcs 8 6 (by norm_num)) (or_lt g8 g8 hw1)) (fun _ h => h) ?_
        le_rfl
      rintro o st' ⟨ho, hwr, hfr, hr, -⟩
      have hP : Pres w₀ (a + 20 * m) (sl A0 m ℓ 6) (sl A0 m ℓ 6 + m) st st' := pres_all hfr
      have f6 := flags_union g8 g8 hwr
      rw [union_self] at f6
      exact ⟨ho, kB hP hb hr (by omega) (sge 6),
        kF hP f2 (by norm_num) (by omega) (Or.inl (sord 2 6 (by norm_num) (by norm_num))),
        kF hP f3 (by norm_num) (by omega) (Or.inl (sord 3 6 (by norm_num) (by norm_num))),
        kF hP f4 (by norm_num) (by omega) (Or.inl (sord 4 6 (by norm_num) (by norm_num))),
        Sm, hSm, f6⟩
    -- Stage 9: the light edges
    have T9 : Triple w p ω P9 (jtProg n m Bc Z (sl A0 m ℓ 7) (sl A0 m ℓ 3) (sl A0 m ℓ 6)
        (sl A0 m ℓ 4)) (fun o st => o = .normal ∧ P10 st) (jCost n m) := by
      refine Boruvka.lift fun st ⟨hb, f2, f3, f4, Sm, hSm, f6⟩ => ?_
      have hJ : JLay w₀ w n m Bc Z (sl A0 m ℓ 7) (sl A0 m ℓ 3) (sl A0 m ℓ 6) (sl A0 m ℓ 4) := by
        have := sl_lt 7 (by norm_num); have := sl_lt 3 (by norm_num)
        have := sl_lt 6 (by norm_num); have := sl_lt 4 (by norm_num)
        have := sge 3; have := sge 7
        refine ⟨hle, hBm, hW0, hZ, b0 7, b0 3, b0 6, b0 4, by omega, by omega, by omega, by omega,
          by omega, ?_, dss 3 7 (by norm_num) (by norm_num), dss 6 7 (by norm_num) (by norm_num),
          dss 4 7 (by norm_num) (by norm_num)⟩
        unfold Disj; omega
      refine triple_conseq (jtProg_triple (p := p) (ω := ω) hJ st (jin_of hR hA0 hI hb f3 f6 f4))
        (fun _ h => h) ?_ le_rfl
      rintro o st' ⟨ho, f7, hfr, hr⟩
      have hP : Pres w₀ (a + 20 * m) (sl A0 m ℓ 7) (sl A0 m ℓ 7 + m) st st' := pres_jt hfr
      exact ⟨ho, kB hP hb hr (by omega) (sge 7),
        kF hP f2 (by norm_num) (by omega) (Or.inl (sord 2 7 (by norm_num) (by norm_num))),
        kF hP f3 (by norm_num) (by omega) (Or.inl (sord 3 7 (by norm_num) (by norm_num))),
        Sm, hSm, f7⟩
    -- Stage 10: copy `B₁` down again
    have T10 : Triple w p ω P10 (cpProg m (sl A0 m ℓ 3) (sl A0 m (ℓ + 1) 0))
        (fun o st => o = .normal ∧ P11 st) (mapC m) := by
      refine Boruvka.lift fun st ⟨hb, f2, f3, Sm, hSm, f7⟩ => ?_
      refine triple_conseq (mapProg_triple (p := p) (ω := ω) st (cl_lt 0 (by norm_num))
        (by have := sl_lt 3 (by norm_num); omega) (by have := sl_lt 3 (by norm_num); omega)
        (dsc 3 0 (by norm_num)) (dsc 3 0 (by norm_num)) (or_lt f3 f3 hw1)) (fun _ h => h) ?_
        le_rfl
      rintro o st' ⟨ho, hwr, hfr, hr, -⟩
      have hP : Pres w₀ (a + 20 * m) (sl A0 m (ℓ + 1) 0) (sl A0 m (ℓ + 1) 0 + m) st st' :=
        pres_all hfr
      have g0 := flags_union f3 f3 hwr
      rw [union_self] at g0
      exact ⟨ho, kB hP hb hr (by omega) (by have := cge 0; omega),
        kF hP f2 (by norm_num) (by omega) (Or.inl (scb 2 0 (by norm_num))),
        Sm, hSm, kF hP f7 (by norm_num) (by omega) (Or.inl (scb 7 0 (by norm_num))), g0⟩
    -- Stage 11: copy the light edges down
    have T11 : Triple w p ω P11 (cpProg m (sl A0 m ℓ 7) (sl A0 m (ℓ + 1) 1))
        (fun o st => o = .normal ∧ P12 st) (mapC m) := by
      refine Boruvka.lift fun st ⟨hb, f2, Sm, hSm, f7, g0⟩ => ?_
      refine triple_conseq (mapProg_triple (p := p) (ω := ω) st (cl_lt 1 (by norm_num))
        (by have := sl_lt 7 (by norm_num); omega) (by have := sl_lt 7 (by norm_num); omega)
        (dsc 7 1 (by norm_num)) (dsc 7 1 (by norm_num)) (or_lt f7 f7 hw1)) (fun _ h => h) ?_
        le_rfl
      rintro o st' ⟨ho, hwr, hfr, hr, -⟩
      have hP : Pres w₀ (a + 20 * m) (sl A0 m (ℓ + 1) 1) (sl A0 m (ℓ + 1) 1 + m) st st' :=
        pres_all hfr
      have g1 := flags_union f7 f7 hwr
      rw [union_self] at g1
      exact ⟨ho, kB hP hb hr (by omega) (by have := cge 1; omega),
        kF hP f2 (by norm_num) (by omega) (Or.inl (scb 2 1 (by norm_num))),
        Sm, hSm, kC hP g0 (by norm_num) le_rfl (Or.inl (cord 0 1 (by norm_num) (by norm_num))),
        g1⟩
    -- Stage 12: recursion on the light edges
    have T12 : Triple w p ω P12 (nodeProg sel n m Bc Z A0 (ℓ + 1) d)
        (fun o st => o = .normal ∧ P13 st) (nodeCost selC n m d) := by
      refine Boruvka.lift fun st ⟨hb, f2, Sm, hSm, g0, g1⟩ => ?_
      refine triple_conseq (ih (ℓ + 1) (by omega) ω st B₁ (Lt Sm)
        (disjoint_of_subset_right (lightB_sub _ _ _) hd₁)
        (nin_of hR hA0 hI hb g0 g1)) (fun _ h => h) ?_ le_rfl
      rintro o st' ⟨ho, g8, hfr, hr⟩
      have hP := childP hfr
      exact ⟨ho, kB hP hb hr (by omega) (by omega),
        kF hP f2 (by norm_num) le_rfl (Or.inl (hfm 2 (by norm_num))), Sm, hSm, g8⟩
    -- Stage 13: the result
    have T13 : Triple w p ω P13 (mapProg .or m (sl A0 m ℓ 2) (sl A0 m (ℓ + 1) 8) (sl A0 m ℓ 8))
        (NPost w₀ G R A0 ℓ B Y S0) (mapC m) := by
      refine Boruvka.lift fun st ⟨hb, f2, Sm, hSm, g8⟩ => ?_
      refine triple_conseq (mapProg_triple (p := p) (ω := ω) st (sl_lt 8 (by norm_num))
        (by have := sl_lt 2 (by norm_num); omega) (by have := cl_lt 8 (by norm_num); omega)
        (dss 2 8 (by norm_num) (by norm_num)) (dcs 8 8 (by norm_num)) (or_lt f2 g8 hw1))
        (fun _ h => h) ?_ le_rfl
      rintro o st' ⟨ho, hwr, hfr, hr, -⟩
      have hP : Pres w₀ (a + 20 * m) (sl A0 m ℓ 8) (sl A0 m ℓ 8 + m) st st' := pres_all hfr
      have hb' := kB hP hb hr (by omega) (sge 8)
      have f8 := flags_union f2 g8 hwr
      have key := kkt_step (G := G) hw hd (hsel B Y hd) hSm
      rw [← hB₁, ← hY₁] at key
      rw [key] at f8
      exact ⟨ho, f8, hb'.1, hb'.2⟩
    rw [nodeProg]
    refine triple_cost_mono (triple_seq T1 (triple_seq T2 (triple_seq T3 (triple_seq T4
      (triple_seq T5 (triple_seq T6 (triple_seq T7 (triple_seq T8 (triple_seq T9
        (triple_seq T10 (triple_seq T11 (triple_seq T12 T13)))))))))))) ?_
    simp only [nodeCost]; omega
/-! ### A selection stage and the top-level statement -/

/-- The trivial selection stage: write `∅` into slot `2` (`[x < x] = 0`). -/
def emptySel (m A0 : ℕ) (ℓ : ℕ) : Stmt := mapProg .lt m (sl A0 m ℓ 0) (sl A0 m ℓ 0) (sl A0 m ℓ 2)

/-- `emptySel` satisfies the selection hypothesis with `bsel = ∅`. -/
theorem emptySel_ok (hR : RLay w₀ w n m Bc Z A0 D) :
    SelOK w₀ w p G R Z A0 D (emptySel m A0) (mapC m) (fun _ _ => ∅) := by
  have hTop := hR.hTop
  intro ℓ hℓ ω S0 B Y _ hI
  set a := RA A0 m ℓ with ha
  have htop : a + 10 * m ≤ RA A0 m (D + 1) := by
    rw [ha, ← RA_succ]; exact RA_mono A0 m (by omega)
  have hw1 : 1 < 2 ^ w := by omega
  refine triple_conseq (mapProg_triple (p := p) (ω := ω) S0
    (by simp only [sl, ← ha]; omega) (by simp only [sl, ← ha]; omega)
    (by simp only [sl, ← ha]; omega) (by unfold Disj; simp only [sl, ← ha]; omega)
    (by unfold Disj; simp only [sl, ← ha]; omega) (lt_lt hI.fB hI.fB hw1)) (fun _ h => h) ?_
    le_rfl
  rintro o st ⟨ho, hwr, hfr, hr, -⟩
  refine ⟨ho, ?_, fun x _ _ hx => hfr x (by simp only [sl, ← ha] at hx ⊢; omega), hr⟩
  have h := flags_diff hI.fB hI.fB hwr
  rwa [sdiff_self] at h

/-- **The machine KKT recursion computes the maximum spanning tree, for every bit stream.**
With distinct weights, `T` the maximum spanning tree of `G`, the flags of `∅` and of all edges in
slots `0, 1` of level `0`, and any selection stage writing forest edges, the program
`nodeProg … 0 D` halts with the flags of `T` in slot `8` of level `0`. -/
theorem kkt_machine_maxST (hR : RLay w₀ w n m Bc Z A0 D) (hw : Function.Injective (W (m := m) R))
    {T : Finset (Fin m)} (hT : G.IsMaxSTOn univ (W R) T)
    {sel : ℕ → Stmt} {selC : ℕ} {bsel : Finset (Fin m) → Finset (Fin m) → Finset (Fin m)}
    (hS : SelOK w₀ w p G R Z A0 D sel selC bsel)
    (hsel : ∀ B Y, Disjoint B Y → bsel B Y ⊆ KKTRec.msfOf G (W R) B Y)
    (ω : ℕ → Bool) (S0 : State) (hI : NIn G R Z A0 0 ∅ univ S0) :
    Triple w p ω (· = S0) (nodeProg sel n m Bc Z A0 0 D)
      (fun o st => o = .normal ∧ FlagsAt (sl A0 m 0 8) T st.mem ∧ st.rmem = S0.rmem)
      (nodeCost selC n m D) := by
  refine triple_conseq (node_ok hR hw hS hsel D 0 (by omega) ω S0 ∅ univ
    (disjoint_empty_left _) hI) (fun _ h => h) ?_ le_rfl
  rintro o st ⟨ho, hf, -, hr⟩
  rw [KKTRec.msfOf_eq_maxST hT hw.injOn] at hf
  exact ⟨ho, hf, hr⟩

/-- The same with the trivial selection stage. -/
theorem kkt_machine_maxST_empty (hR : RLay w₀ w n m Bc Z A0 D)
    (hw : Function.Injective (W (m := m) R)) {T : Finset (Fin m)} (hT : G.IsMaxSTOn univ (W R) T)
    (ω : ℕ → Bool) (S0 : State) (hI : NIn G R Z A0 0 ∅ univ S0) :
    Triple w p ω (· = S0) (nodeProg (emptySel m A0) n m Bc Z A0 0 D)
      (fun o st => o = .normal ∧ FlagsAt (sl A0 m 0 8) T st.mem ∧ st.rmem = S0.rmem)
      (nodeCost (mapC m) n m D) :=
  kkt_machine_maxST hR hw hT (emptySel_ok hR) (fun _ _ _ => empty_subset _) ω S0 hI

/-- The machine's output is also the mathematical recursion `KKTRec.kkt` with the same selection
rule, for **any** coin tree (both equal `msfOf B Y`). -/
theorem node_eq_kkt (hR : RLay w₀ w n m Bc Z A0 D) (hw : Function.Injective (W (m := m) R))
    {sel : ℕ → Stmt} {selC : ℕ} {bsel : Finset (Fin m) → Finset (Fin m) → Finset (Fin m)}
    (hS : SelOK w₀ w p G R Z A0 D sel selC bsel)
    (hsel : ∀ B Y, Disjoint B Y → bsel B Y ⊆ KKTRec.msfOf G (W R) B Y)
    {d ℓ : ℕ} (hℓ : ℓ + d ≤ D) (ω : ℕ → Bool) (S0 : State) {B Y : Finset (Fin m)}
    (hd : Disjoint B Y) (hI : NIn G R Z A0 ℓ B Y S0) (q : List Bool)
    (c : List Bool → Fin m → Bool) :
    Triple w p ω (· = S0) (nodeProg sel n m Bc Z A0 ℓ d)
      (fun o st => o = .normal ∧ FlagsAt (sl A0 m ℓ 8) (KKTRec.kkt G (W R) bsel d q c B Y) st.mem)
      (nodeCost selC n m d) := by
  refine triple_conseq (node_ok hR hw hS hsel d ℓ hℓ ω S0 B Y hd hI) (fun _ h => h) ?_ le_rfl
  rintro o st ⟨ho, hf, -, -⟩
  rw [KKTRec.kkt_correct' hw bsel hsel d q c B Y hd]
  exact ⟨ho, hf⟩

end Node

end

end ExactMinCut.Model.Programs.KKTMachine

import Mathlib
import ExactMinCut.Model.Programs.KKTNode21

/-!
# Compacted-list KKT, part 22: `mid`, `post`, leaf; the per-node-size program's correctness

* `mid_T2`: set the forest flags from the returned list, the light filter **at the node's label
  bound `n'`** (stored at `NC` by `pre`) on the child list, record its length, clear the flags.
  Cost **`cmidF n' M = lightCost n' M + 88 M + 59`** with `n'` the node's label bound and `M` the
  child list's length.
* `post_T2`: append the returned list to the selected list; cost **`cpostF c = 124 c + 24`** with
  `c` the returned list's length.
* `leaf_T2`: the empty list; cost `3`.
* `nodeSpec2`: the `NodeSpecL` instance, and **`kktListProgN_maxST`**: for every bit stream, the
  program's output list at level `0` has distinct identifiers and identifier set the maximum
  spanning tree (injective weights).
-/

namespace ExactMinCut.Model.Programs.KKTNode22

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTNode20 ExactMinCut.Model.Programs.KKTNode21
open ExactMinCut.Model.Programs.KKTNode (RepL listAt entry ad ListLT)

noncomputable section

/-! ### Auxiliary facts -/

section Aux

variable {n m : ℕ}

lemma setMem_flags {F : Finset (Fin m)} {l : List (ℕ × ℕ × ℕ)} (hF : IdList F l)
    (mem : ℕ → ℕ) (K v : ℕ) (e : Fin m) :
    KKTNode16.setMem mem K v l (K + e) = if e ∈ F then v else mem (K + e) := by
  obtain ⟨-, hl, hs⟩ := hF
  split_ifs with he
  · rw [← hs] at he
    simp only [KKTNode.idSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨t, ht, hte⟩ := he
    rw [← hte]; exact KKTNode16.setMem_of_mem ht
  · refine KKTNode16.setMem_of_not fun t ht h => he ?_
    rw [← hs]
    simp only [KKTNode.idSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨t, ht, by omega⟩

lemma setMem_away {l : List (ℕ × ℕ × ℕ)} (hl : ∀ t ∈ l, t.2.2 < m) (mem : ℕ → ℕ)
    (K v x : ℕ) (hx : x < K ∨ K + m ≤ x) : KKTNode16.setMem mem K v l x = mem x :=
  KKTNode16.setMem_of_not fun t ht h => by have := hl t ht; omega

/-- Every forest edge of a sample `S ⊆ Y` is listed in a representation of `(B, Y)`. -/
lemma msfOf_sub_listed {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ}
    {B Y S : Finset (Fin m)} {Lb : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)} (hR : RepL G B Y Lb l)
    (hS : S ⊆ Y) {e : Fin m} (he : e ∈ KKTRec.msfOf G wt B S) : ∃ t ∈ l, t.2.2 = e.val := by
  classical
  unfold KKTRec.msfOf at he
  obtain ⟨heS, hnj⟩ := Finset.mem_filter.1 he
  refine (hR.cover e).1 ⟨hS heS, fun hL => hnj ?_⟩
  exact KKTNode13.joined_mono Finset.subset_union_left ((hR.lab _ _).1 hL)

/-- An identifier list whose set is covered by the identifiers of `l'` is no longer than `l'`. -/
lemma IdList.length_le_of {F : Finset (Fin m)} {l l' : List (ℕ × ℕ × ℕ)} (h : IdList F l)
    (hsub : ∀ e ∈ F, ∃ t ∈ l', t.2.2 = e.val) : l.length ≤ l'.length := by
  obtain ⟨hn, hl, hs⟩ := h
  have hss : (l.map fun t => t.2.2).toFinset ⊆ (l'.map fun t => t.2.2).toFinset := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx ⊢
    obtain ⟨t, ht, rfl⟩ := hx
    have he : (⟨t.2.2, hl t ht⟩ : Fin m) ∈ KKTNode.idSet m l := by
      simp only [KKTNode.idSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨t, ht, rfl⟩
    rw [hs] at he
    exact hsub _ he
  have h1 := Finset.card_le_card hss
  rw [List.toFinset_card_of_nodup hn, List.length_map] at h1
  exact h1.trans ((List.toFinset_card_le _).trans (by rw [List.length_map]))

lemma lightCost_mono2 {a b M M' : ℕ} (ha : a ≤ b) (hM : M ≤ M') :
    KKTNode.lightCost a M ≤ KKTNode.lightCost b M' := by
  unfold KKTNode.lightCost
  have h1 : Nat.clog 2 a ≤ Nat.clog 2 b := Nat.clog_mono_right 2 ha
  have h2 := Nat.mul_le_mul h1 hM
  have h3 := Nat.mul_le_mul h1 ha
  omega

end Aux

/-! ### The `mid` stage -/

/-- The cost of `mid` as a function of the node's label bound `n'` and child length `M`. -/
def cmidF (n' M : ℕ) : ℕ := KKTNode.lightCost n' M + 88 * M + 59

section Mid

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar2}

theorem mid_T2 (hk : KOK2 w n m k) {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ}
    (hw : Function.Injective wt) (ω : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ < k.D)
    {B₁ Y₁ S B' : Finset (Fin m)} (hSY : S ⊆ Y₁) (S1 : State) (hsel : Sel2 k ℓ B' S1)
    (hkid : Kid2 G wt k ℓ B₁ Y₁ S1) (hout : Out2 k (ℓ + 1) (KKTRec.msfOf G wt B₁ S) S1) :
    Triple w p ω (· = S1) (midS2 m k ℓ)
      (fun o st => o = .normal ∧ Sel2 k ℓ B' st ∧
        In2 G wt k (ℓ + 1) B₁ (KKTRec.lightB G wt B₁ (KKTRec.msfOf G wt B₁ S) Y₁) st ∧
        Fr2 m k ℓ S1 st)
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
  -- step 2: set the forest flags
  have t2 := KKTNode16.flagProg_triple (w := w) (p := p) (ω := ω)
    (L := b + 16 * m + 4 + 10 * m + 3) (F := k.K) (v := 1) (rc := 250) (c := cF) S2
    (by norm_num) h2250 (by omega) (by omega)
    (fun i hi => by rw [h2mem]; have := hids _ (KKTNode.entry_mem_listAt hi); omega)
    (fun i hi => Or.inl (by rw [h2mem]; have := hids _ (KKTNode.entry_mem_listAt hi); omega))
  refine triple_cost_mono (triple_seq t2 (Boruvka.lift (B := 44 * M + Lc + 46)
    fun S3 hS3 => ?_)) (by omega)
  obtain ⟨h3mem, h3r, -, h3regs⟩ := hS3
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
  have t5 := KKTNode19.lightNodeRT_triple (w := w) (p := p) (ω := ω) (G := G) (B := B₁)
    (Y := Y₁) (wt := wt) (Lb := Lb) (L := b + 7 * m + 2) (K := k.K) (O := k.Z + 4 * m)
    (Z := k.Z) (M := M) (n' := n') (RB := k.RB) (B0 := k.B0) (Oout := b + 16 * m + 4)
    (w₀ := k.w₀) (w₁ := k.w₁) S5 hn'0 h5200 h5201 hR5 hLt5 hw hSY hW5 hfl5 (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hk.w01 hk.w1w (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
  refine triple_cost_mono (triple_seq t5 (Boruvka.lift (B := 44 * M + 16)
    fun S6 hS6 => ?_)) (by omega)
  obtain ⟨hrep6, hlt6, hfr6, hr6, -, -, -⟩ := hS6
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
  obtain ⟨ho, hmF, hrF, -, -⟩ := hst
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
  refine ⟨ho, ?_, ⟨⟨Lb, ?_, ?_⟩, glob_of_fr hk hfrF hG, ?_⟩, hfrF⟩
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

end Mid

/-! ### The `post` and leaf stages -/

/-- The cost of `post` as a function of the returned list's length. -/
def cpostF (c : ℕ) : ℕ := 124 * c + 24

section PostLeaf

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar2}

theorem post_T2 (hk : KOK2 w n m k) (ω : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ < k.D)
    {B' F : Finset (Fin m)} (hd : Disjoint B' F) (S2 : State) (hsel : Sel2 k ℓ B' S2)
    (hout : Out2 k (ℓ + 1) F S2) :
    Triple w p ω (· = S2) (postS2 m k ℓ)
      (fun o st => o = .normal ∧ Out2 k ℓ (B' ∪ F) st ∧ Fr2 m k ℓ S2 st)
      (cpostF (S2.mem (SLEN k.H m (ℓ + 1)))) := by
  have htop := top_lvl2 hk (le_of_lt hℓ)
  simp only [Sel2, Out2, postS2, SL, SLEN, bs2_succ] at hsel hout htop ⊢
  unfold Sz2 at htop
  set b := bs2 k.H m ℓ with hb
  set ca := S2.mem (b + 16 * m + 3) with hca
  set cb := S2.mem (b + 16 * m + 4 + 16 * m + 3) with hcb
  have hcam : ca ≤ m := by have := hsel.length_le; rwa [listAt_len] at this
  have hcbm : cb ≤ m := by have := hout.length_le; rwa [listAt_len] at this
  have hw2 := hk.hw2
  have t1 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S2) (r := 251)
    (e := .load (.const (b + 16 * m + 3))) (v := ca) (by simp [Expr.eval]; omega)
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := 124 * cb + 20)
    fun S3 hS3 => ?_)) (by unfold cpostF; simp only [Expr.size]; omega)
  have h3mem : S3.mem = S2.mem := by rw [hS3]
  have h3251 : S3.regs 251 = ca := by rw [hS3]; simp
  have t2 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S3) (r := 252)
    (e := .load (.const (b + 16 * m + 4 + 16 * m + 3))) (v := cb)
    (by simp [Expr.eval, h3mem]; omega)
  refine triple_cost_mono (triple_seq t2 (Boruvka.lift (B := 124 * cb + 16)
    fun S4 hS4 => ?_)) (by simp only [Expr.size]; omega)
  have h4mem : S4.mem = S2.mem := by rw [hS4, h3mem]
  have h4251 : S4.regs 251 = ca := by rw [hS4]; simp [h3251]
  have h4252 : S4.regs 252 = cb := by rw [hS4]; simp
  have h4r : S4.rmem = S2.rmem := by rw [hS4, hS3]
  have t3 := KKTNode16.appProg_triple (w := w) (p := p) (ω := ω)
    (B := b + 16 * m + 4 + 10 * m + 3) (O := b + 10 * m + 3) (ra := 251) (rb := 252) (ca := ca)
    (cb := cb) S4 (by norm_num) (by norm_num) h4251 h4252 (by omega) (by omega)
    (Or.inr (by omega))
  refine triple_cost_mono (triple_seq t3 (Boruvka.lift (B := 3) fun S5 hS5 => ?_)) (by omega)
  obtain ⟨h5243, hl5, hfr5, hr5, -, -⟩ := hS5
  have t4 := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S5) (a := .const (b + 16 * m + 3))
    (e := .reg 243) (x := b + 16 * m + 3) (v := ca + cb) (by simp [Expr.eval]; omega)
    (by simp [Expr.eval, h5243])
  refine triple_conseq t4 (fun _ h => h) (fun o st hst => ?_) (by simp only [Expr.size]; omega)
  obtain ⟨ho, hstF⟩ := hst
  have hmF : st.mem = Function.update S5.mem (b + 16 * m + 3) (ca + cb) := by rw [hstF]
  have hrF : st.rmem = S5.rmem := by rw [hstF]
  refine ⟨ho, ?_, fun x hx1 hx2 => ?_, fun x _ => by rw [hrF, hr5, h4r]⟩
  · rw [hmF, Function.update_self, listAt_eq_of (m2 := S5.mem)
      (fun x _ hx => Function.update_of_ne (by omega) _ _), hl5, h4mem]
    exact IdList.append hsel hout hd
  · rw [hmF, Function.update_of_ne (by omega), hfr5 x (Or.inl (by omega)), h4mem]

theorem leaf_T2 (hk : KOK2 w n m k) (hD : (n : ℝ) < 4 ^ k.D) {G : Multigraph (Fin n) (Fin m)}
    {wt : Fin m → ℝ} (ω : ℕ → Bool) {B Y : Finset (Fin m)} (S0 : State)
    (hI : In2 G wt k k.D B Y S0) :
    Triple w p ω (· = S0) (leafS2 m k k.D)
      (fun o st => o = .normal ∧ Out2 k k.D (KKTRec.msfOf G wt B Y) st ∧ Fr2 m k k.D S0 st) 3 := by
  have hemp : KKTRec.msfOf G wt B Y = ∅ := KKTNode13.msfOf_empty_of_rank hI.2.2 hD
  rw [hemp]
  have htop := top_lvl2 hk (le_refl k.D)
  unfold Sz2 at htop
  have hw2 := hk.hw2
  simp only [Out2, leafS2, SL, SLEN]
  have t := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S0)
    (a := .const (bs2 k.H m k.D + 16 * m + 3)) (e := .const 0)
    (x := bs2 k.H m k.D + 16 * m + 3) (v := 0) (by simp [Expr.eval]; omega)
    (by simp only [Expr.eval]; split_ifs <;> first | rfl | omega)
  refine triple_conseq t (fun _ h => h) (fun o st hst => ?_) (by simp only [Expr.size]; omega)
  obtain ⟨ho, hstF⟩ := hst
  have hmF : st.mem = Function.update S0.mem (bs2 k.H m k.D + 16 * m + 3) 0 := by rw [hstF]
  refine ⟨ho, ?_, fun x _ hx => ?_, fun x _ => by rw [hstF]⟩
  · rw [hmF, Function.update_self]
    simp only [listAt, List.ofFn_zero]
    exact IdList.nil
  · rw [hmF, Function.update_of_ne (by omega)]

end PostLeaf

/-! ### The interface instance and the concrete correctness theorem -/

section Instance

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar2}

lemma sel_stab2 (hk : KOK2 w n m k) (ℓ : ℕ) (B' : Finset (Fin m)) (a b : State)
    (h : Sel2 k ℓ B' a) (hf : Fr2 m k (ℓ + 1) a b) : Sel2 k ℓ B' b := by
  have hKH : k.K ≤ k.H := by have := hk.KMP; have := hk.MPH; omega
  have hHb := H_le_bs2 k.H m ℓ
  have hb1 := bs2_succ k.H m ℓ
  simp only [Sel2, SL, SLEN] at h ⊢
  have hlen := h.length_le
  rw [listAt_len] at hlen
  rw [hf.1 _ (by omega) (by omega), listAt_eq_of (m2 := a.mem)
    (fun x hx1 hx2 => hf.1 x (by omega) (by omega))]
  exact h

lemma kid_stab2 (hk : KOK2 w n m k) {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ}
    (ℓ : ℕ) (B Y : Finset (Fin m)) (a b : State)
    (h : Kid2 G wt k ℓ B Y a) (hf : Fr2 m k (ℓ + 1) a b) : Kid2 G wt k ℓ B Y b := by
  have hKH : k.K ≤ k.H := by have := hk.KMP; have := hk.MPH; omega
  have hHb := H_le_bs2 k.H m ℓ
  have hb1 := bs2_succ k.H m ℓ
  obtain ⟨⟨Lb, hR, hLT⟩, h0, hn, hG, hrk⟩ := h
  simp only [CH, CLEN, NC] at hR hLT h0 hn ⊢
  have hlen := KKTNode13.RepL.length_le_m hR
  rw [listAt_len] at hlen
  have e1 : b.mem (bs2 k.H m ℓ + 10 * m + 2) = a.mem (bs2 k.H m ℓ + 10 * m + 2) :=
    hf.1 _ (by omega) (by omega)
  have e2 : b.mem (bs2 k.H m ℓ + 7 * m + 1) = a.mem (bs2 k.H m ℓ + 7 * m + 1) :=
    hf.1 _ (by omega) (by omega)
  have hl : listAt b.mem (bs2 k.H m ℓ + 7 * m + 2) (a.mem (bs2 k.H m ℓ + 10 * m + 2)) =
      listAt a.mem (bs2 k.H m ℓ + 7 * m + 2) (a.mem (bs2 k.H m ℓ + 10 * m + 2)) :=
    listAt_eq_of fun x hx1 hx2 => hf.1 x (by omega) (by omega)
  refine ⟨⟨Lb, ?_, ?_⟩, ?_, ?_, glob_of_fr hk (fr2_succ ℓ a b hf) hG, hrk⟩
  · simp only [CH, CLEN]; rw [e1, hl]; exact hR
  · simp only [CH, CLEN, NC]; rw [e1, e2, hl]; exact hLT
  · simp only [NC]; rw [e2]; exact h0
  · simp only [NC]; rw [e2]; exact hn

/-- **The interface instance** of the per-node-size program (stage costs at the top sizes). -/
def nodeSpec2 (hk : KOK2 w n m k) (hD : (n : ℝ) < 4 ^ k.D) (G : Multigraph (Fin n) (Fin m))
    (wt : Fin m → ℝ) (hw : Function.Injective wt) :
    NodeSpecL w p G wt (KKTRec.boruvka2Sel G wt) (stages2 m k) k.D (cpreF m) (cmidF n m)
      (cpostF m) 3 where
  In := In2 G wt k
  Out := Out2 k
  Sel := Sel2 k
  Kid := Kid2 G wt k
  Fr := Fr2 m k
  fr_trans := fr2_trans
  fr_succ := fr2_succ
  sel_stab := sel_stab2 hk
  kid_stab := kid_stab2 hk
  pre_ok := fun ω ℓ hℓ B Y S0 hd hI => by
    have hM : S0.mem (LEN k.H m ℓ) ≤ m := by
      obtain ⟨⟨_, hR, _⟩, _, _⟩ := hI
      have := KKTNode13.RepL.length_le_m hR
      rwa [listAt_len] at this
    exact triple_cost_mono (pre_T2 hk hw ω hℓ hd S0 hI) (by unfold cpreF; omega)
  mid_ok := fun ω ℓ hℓ B₁ Y₁ S B' S1 hSY hsel hkid hout => by
    have hM : S1.mem (CLEN k.H m ℓ) ≤ m := by
      obtain ⟨⟨_, hR, _⟩, _, _⟩ := hkid
      have := KKTNode13.RepL.length_le_m hR
      rwa [listAt_len] at this
    have hn' : S1.mem (NC k.H m ℓ) ≤ n := hkid.2.2.1
    refine triple_cost_mono (mid_T2 hk hw ω hℓ hSY S1 hsel hkid hout) ?_
    unfold cmidF
    have := lightCost_mono2 hn' hM
    omega
  post_ok := fun ω ℓ hℓ B' F S2 hd hsel hout => by
    have hc : S2.mem (SLEN k.H m (ℓ + 1)) ≤ m := by
      have := hout.length_le
      rwa [listAt_len] at this
    exact triple_cost_mono (post_T2 hk ω hℓ hd S2 hsel hout) (by unfold cpostF; omega)
  leaf_ok := fun ω B Y S0 hI => leaf_T2 hk hD ω S0 hI

/-- **The per-node-size compacted-list KKT program computes the maximum spanning tree, for every
bit stream.** From the edge list of `G` at level `0` (labels `< n`), the weights in real memory
and the all-zero flag and map arrays, the program `listNode (stages2 m k) 0 D` halts with a list
at level `0`'s output region whose identifiers are distinct and form exactly the maximum
spanning tree `T` (injective weights); the cost is `listNodeCost` of the stage costs. -/
theorem kktListProgN_maxST (hk : KOK2 w n m k) (hD : (n : ℝ) < 4 ^ k.D)
    {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ} (hw : Function.Injective wt)
    (ω : ℕ → Bool) (S0 : State)
    (hin : LRep G ∅ univ (Lst k.H m 0) (LEN k.H m 0) n S0) (hW : Glob (n := n) wt k S0)
    {T : Finset (Fin m)} (hT : G.IsMaxSTOn univ wt T) :
    Triple w p ω (· = S0) (KKTNode10.listNode (stages2 m k) 0 k.D)
      (fun o st => o = .normal ∧ IdList T (listAt st.mem (SL k.H m 0) (st.mem (SLEN k.H m 0))))
      (KKTNode10.listNodeCost (cpreF m) (cmidF n m) (cpostF m) 3 k.D) := by
  have hI : In2 G wt k 0 ∅ univ S0 := by
    refine ⟨hin, hW, ?_⟩
    have := KKTNode13.rk_le_card (G := G) (∅ : Finset (Fin m)) univ
    simp only [Fintype.card_fin, pow_zero, mul_one] at this ⊢
    exact this
  have h := listNode_maxSTL (nodeSpec2 (p := p) hk hD G wt hw) hw
    (fun B Y hd => KKTRec.boruvka2Sel_subset hw hd) ω S0 hI hT
  exact triple_conseq h (fun _ h => h) (fun o st hst => ⟨hst.1, hst.2.1⟩) le_rfl

end Instance

end

end ExactMinCut.Model.Programs.KKTNode22

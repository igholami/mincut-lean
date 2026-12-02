import Mathlib
import ExactMinCut.Model.Programs.KKTNode25

/-!
# Compacted-list KKT, part 26: the stages with list order, stream positions and length cells

The stage theorems of `KKTNode21`/`KKTNode22` restated with the facts the history-dependent
interface `KKTNode23.NodeSpecR` needs:

* `preO_T2`: additionally the child list's identifiers are a sublist of the node's; the sample at
  level `ℓ + 1` is exactly `sampL ω pos` of the child list (the coin filter at the **starting**
  stream position), and its identifier set is the sample set; the stream position advances by
  exactly the child length; the label count is `≤ 2M + 1`; the length cell `LEN ℓ` is kept.
* `postO_T2`, `leafO_T2`: the stream position and `LEN ℓ` are kept, and the output length is
  the sum of the two input lengths (resp. `0`).
-/

namespace ExactMinCut.Model.Programs.KKTNode21

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTNode20
open ExactMinCut.Model.Programs.KKTNode (RepL listAt entry ad ListLT)

noncomputable section

/-- The sample depends on memory only through the list region. -/
lemma sampL_congr {m1 m2 : ℕ → ℕ} {a c : ℕ} (ω : ℕ → Bool) (pos : ℕ)
    (h : ∀ x, a ≤ x → x < a + 3 * c → m1 x = m2 x) :
    KKTNode.sampL ω pos m1 a c = KKTNode.sampL ω pos m2 a c := by
  unfold KKTNode.sampL
  refine List.filterMap_congr fun j hj => ?_
  have hj' := List.mem_range.1 hj
  have : entry m1 a j = entry m2 a j := by
    simp only [entry, ad]
    rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega)]
  rw [this]

section PreO

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar2}

/-- **`pre_T2` with order, sample and stream position.** -/
theorem preO_T2 (hk : KOK2 w n m k) {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ}
    (hw : Function.Injective wt) (ω : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ < k.D)
    {B Y : Finset (Fin m)} (hd : Disjoint B Y) (S0 : State) (hI : In2 G wt k ℓ B Y S0) :
    Triple w p ω (· = S0) (preS2 m k ℓ)
      (fun o st => o = .normal ∧ Sel2 k ℓ (KKTRec.boruvka2Sel G wt B Y) st ∧
        Kid2 G wt k ℓ (B ∪ KKTRec.boruvka2Sel G wt B Y) (Y \ KKTRec.boruvka2Sel G wt B Y) st ∧
        (∃ S, S ⊆ Y \ KKTRec.boruvka2Sel G wt B Y ∧
          (∀ e : Fin m, e ∈ S ↔
            ∃ t ∈ listAt st.mem (Lst k.H m (ℓ + 1)) (st.mem (LEN k.H m (ℓ + 1))), t.2.2 = e.val) ∧
          In2 G wt k (ℓ + 1) (B ∪ KKTRec.boruvka2Sel G wt B Y) S st) ∧ Fr2 m k ℓ S0 st ∧
        st.pos = S0.pos + st.mem (CLEN k.H m ℓ) ∧
        ((listAt st.mem (CH k.H m ℓ) (st.mem (CLEN k.H m ℓ))).map fun t => t.2.2).Sublist
          ((listAt S0.mem (Lst k.H m ℓ) (S0.mem (LEN k.H m ℓ))).map fun t => t.2.2) ∧
        listAt st.mem (Lst k.H m (ℓ + 1)) (st.mem (LEN k.H m (ℓ + 1))) =
          KKTNode.sampL ω S0.pos st.mem (CH k.H m ℓ) (st.mem (CLEN k.H m ℓ)) ∧
        st.mem (NC k.H m ℓ) ≤ 2 * S0.mem (LEN k.H m ℓ) + 1 ∧
        st.mem (LEN k.H m ℓ) = S0.mem (LEN k.H m ℓ))
      (cpreF (S0.mem (LEN k.H m ℓ))) := by
  obtain ⟨⟨Lb, hR, hLT⟩, hG, hrk⟩ := hI
  set sel := KKTRec.boruvka2Sel G wt B Y with hsel
  have htop := top_lvl2 hk (le_of_lt hℓ)
  have hHb : k.H ≤ bs2 k.H m ℓ := H_le_bs2 _ _ _
  simp only [preS2, Lst, LEN, RN, FL, NC, CH, CLEN, SL, SLEN, bs2_succ] at hR hLT htop ⊢
  set b := bs2 k.H m ℓ with hb
  set M := S0.mem (b + 3 * m) with hMdef
  have hM : M ≤ m := by have := KKTNode13.RepL.length_le_m hR; rwa [listAt_len] at this
  unfold Sz2 at htop
  have hm1 := m_lt_w1' hk
  have hw1 := w1_le_w' hk
  have hv1 := v0_le_w1 hk
  have hK1 := hk.w1K
  have hKMP := hk.KMP
  have hMPH := hk.MPH
  have hnw : n < 2 ^ w := by have := hk.nw; omega
  have hn0 := hk.hn
  have hw2 := hk.hw2
  -- step 1: `r201 := mem LEN`
  have t1 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S0) (r := 201)
    (e := .load (.const (b + 3 * m))) (v := M) (by simp [Expr.eval]; omega)
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := 5000 * M + 1990)
    fun S1 hS1 => ?_)) (by unfold cpreF; simp only [Expr.size]; omega)
  have h1mem : S1.mem = S0.mem := by rw [hS1]
  have h1r : S1.rmem = S0.rmem := by rw [hS1]
  have h1pos : S1.pos = S0.pos := by rw [hS1]
  have h1201 : S1.regs 201 = M := by rw [hS1]; simp
  -- step 2: renumbering
  have hR1 : RepL G B Y Lb (listAt S1.mem b M) := by rw [h1mem]; exact hR
  have t2 := KKTNode.renum0ProgR_triple (w := w) (p := p) (ω := ω) (G := G) (B := B) (Y := Y)
    (Lb := Lb) (L := b) (MP := k.MP) (O := b + 3 * m + 1) (M := M) (nb := n) S1 h1201 hR1
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
    (Or.inl (by omega))
    (fun j hj => by
      have := hLT _ (KKTNode.entry_mem_listAt (mem := S0.mem) (L := b) hj)
      rw [h1mem]; exact ⟨this.1, this.2⟩)
    (fun a ha => by rw [h1mem]; exact hG.2.2 a ha)
  refine triple_cost_mono (triple_seq t2 (Boruvka.lift (B := 4650 * M + 1890)
    fun S2 hS2 => ?_)) (by omega)
  obtain ⟨-, hcl2, hrep2, -, hc2M, hc2n, hlt2, -, -, hmp2, hfr2, hr2, hpos2, h2201⟩ := hS2
  set c := S2.regs 200 with hc
  set Lb2 := fun x => KKTNode.renumP
    (KKTNode.renumF (KKTNode.mapOf S1.mem k.MP) (KKTNode.endsL (listAt S1.mem b M))).1
    (KKTNode.renumF (KKTNode.mapOf S1.mem k.MP) (KKTNode.endsL (listAt S1.mem b M))).2
    (KKTNode.endsL (listAt S1.mem b M)).toFinset (Lb x) - 1 with hLb2
  have h2201' : S2.regs 201 = M := by rw [h2201, h1201]
  -- step 3: `r200 := max(c, 1)`
  set n' := c + (1 - c) with hn'
  have t3 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S2) (r := 200)
    (e := .bin .add (.reg 200) (.bin .sub (.const 1) (.reg 200))) (v := n')
    (by simp [Expr.eval, BinOp.eval, ← hc, show 1 < 2 ^ w by omega,
      show 1 - c < 2 ^ w by omega, show c + (1 - c) < 2 ^ w by omega]; rfl)
  refine triple_cost_mono (triple_seq t3 (Boruvka.lift (B := 4650 * M + 1880)
    fun S3 hS3 => ?_)) (by simp only [Expr.size]; omega)
  have h3mem : S3.mem = S2.mem := by rw [hS3]
  have h3r : S3.rmem = S2.rmem := by rw [hS3]
  have h3pos : S3.pos = S2.pos := by rw [hS3]
  have h3200 : S3.regs 200 = n' := by rw [hS3]; simp
  have h3pos' : S3.pos = S2.pos := by rw [hS3]
  have h3201 : S3.regs 201 = M := by rw [hS3]; simp [h2201']
  have hn'pos : 0 < n' := by omega
  have hn'n : n' ≤ n := by omega
  have hcn' : c ≤ n' := by omega
  have hn'M : n' ≤ 2 * M + 1 := by omega
  -- the list at `b` is unchanged so far
  have hlow2 : ∀ x, k.K ≤ x → x < b + 3 * m + 1 → S2.mem x = S0.mem x := by
    intro x hx1 hx2
    by_cases hx : k.MP ≤ x ∧ x < k.MP + n
    · obtain ⟨a, rfl⟩ : ∃ a, x = k.MP + a := ⟨x - k.MP, by omega⟩
      rw [hmp2 a (by omega), hG.2.2 a (by omega)]
    · rw [hfr2 x (by omega) (Or.inl (by omega)), h1mem]
  have hL3 : listAt S3.mem b M = listAt S0.mem b M := by
    rw [h3mem]; exact listAt_eq_of fun x hx1 hx2 => hlow2 x (by omega) (by omega)
  -- step 4: clear the listed flags
  have hids : ∀ i < M, (entry S3.mem b i).2.2 < m := fun i hi => by
    have e := KKTNode.entry_mem_listAt (mem := S3.mem) (L := b) hi
    exact hR.idlt _ (by rw [← hL3]; exact e)
  have t4 := KKTNode16.flagProg_triple (w := w) (p := p) (ω := ω) (L := b)
    (F := b + 6 * m + 1) (v := 0) (rc := 201) (c := M) S3 (by norm_num) h3201 (by omega)
    (by omega) (fun i hi => by have := hids i hi; omega)
    (fun i hi => Or.inr (by have := hids i hi; omega))
  refine triple_cost_mono (triple_seq t4 (Boruvka.lift (B := 4600 * M + 1870)
    fun S4 hS4 => ?_)) (by omega)
  obtain ⟨h4mem, h4r, h4pos, h4regs⟩ := hS4
  have h4200 : S4.regs 200 = n' := by rw [h4regs 200 (by norm_num) (by norm_num), h3200]
  have h4201 : S4.regs 201 = M := by rw [h4regs 201 (by norm_num) (by norm_num), h3201]
  have hflagaway : ∀ x, x < b + 6 * m + 1 → S4.mem x = S3.mem x := fun x hx => by
    rw [h4mem]; exact KKTNode16.setMem_of_not fun t _ h => by omega
  -- step 5: two Borůvka rounds
  have hRN4 : listAt S4.mem (b + 3 * m + 1) M = listAt S2.mem (b + 3 * m + 1) M := by
    rw [← h3mem]; exact listAt_eq_of fun x _ hx => hflagaway x (by omega)
  have hR4 : RepL G B Y Lb2 (listAt S4.mem (b + 3 * m + 1) M) := by rw [hRN4]; exact hrep2
  have hLT4 : ListLT (listAt S4.mem (b + 3 * m + 1) M) n' := by
    rw [hRN4]; exact fun t ht => ⟨lt_of_lt_of_le (hlt2 t ht).1 hcn',
      lt_of_lt_of_le (hlt2 t ht).2 hcn'⟩
  have hW4 : ∀ e : Fin m, S4.rmem (k.RB + e) = wt e := fun e => by
    rw [h4r, h3r, hr2, h1r]; exact hG.1 e
  have t5 := KKTNode.round2RTO_triple (w := w) (p := p) (ω := ω) (G := G) (B := B) (Y := Y)
    (wt := wt) (Lb := Lb2) (L := b + 3 * m + 1) (A := k.A) (RB := k.RB) (Bc := k.Bc)
    (Bb := k.Bb) (Co := k.Co) (FL := b + 6 * m + 1) (O := b + 7 * m + 2) (w₀ := k.v₀) (n' := n')
    (M := M) S4 h4200 h4201 hn'pos hn'n (fun M' hM' => hk.lay n' hn'n hn'pos M' (by omega))
    hk.v0w (by omega) (by omega) (by omega) (by have := hk.BcH; omega) (by omega)
    (by have := hk.RBm; omega) hk.RBw hR4 hLT4 hW4 hw
  refine triple_cost_mono (triple_seq t5 (Boruvka.lift (B := 340 * M + 630)
    fun S5 hS5 => ?_)) (by omega)
  obtain ⟨hfl5, h57₅, ⟨L', hrep5, hlt5⟩, hfr5, hr5, hpos5, h5200, hsub5⟩ := hS5
  set M₂ := S5.regs 57 with hM₂
  have hM₂m : M₂ ≤ m := le_trans h57₅ hM
  -- step 6: store `n'` at `NC`
  have t6 := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S5) (a := .const (b + 7 * m + 1))
    (e := .reg 200) (x := b + 7 * m + 1) (v := n') (by simp [Expr.eval]; omega)
    (by simp [Expr.eval, h5200])
  refine triple_cost_mono (triple_seq t6 (Boruvka.lift (B := 340 * M + 620)
    fun S6 hS6 => ?_)) (by simp only [Expr.size]; omega)
  have h6mem : S6.mem = Function.update S5.mem (b + 7 * m + 1) n' := by rw [hS6]
  have h6r : S6.rmem = S5.rmem := by rw [hS6]
  have h6pos : S6.pos = S5.pos := by rw [hS6]
  have h657 : S6.regs 57 = M₂ := by rw [hS6]
  -- step 7: store the child length at `CLEN`
  have t7 := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S6) (a := .const (b + 10 * m + 2))
    (e := .reg 57) (x := b + 10 * m + 2) (v := M₂) (by simp [Expr.eval]; omega)
    (by simp [Expr.eval, h657])
  refine triple_cost_mono (triple_seq t7 (Boruvka.lift (B := 340 * M + 610)
    fun S7 hS7 => ?_)) (by simp only [Expr.size]; omega)
  have h7mem : S7.mem = Function.update S6.mem (b + 10 * m + 2) M₂ := by rw [hS7]
  have h7r : S7.rmem = S5.rmem := by rw [hS7, h6r]
  have h7pos : S7.pos = S5.pos := by rw [hS7, h6pos]
  -- memory of `S7` relative to `S5`
  have m75 : ∀ x, x ≠ b + 7 * m + 1 → x ≠ b + 10 * m + 2 → S7.mem x = S5.mem x :=
    fun x h1 h2 => by
      rw [h7mem, Function.update_of_ne h2, h6mem, Function.update_of_ne h1]
  -- the node list is still in place
  have hlow5 : ∀ x, k.K ≤ x → x < b + 3 * m + 1 → S5.mem x = S0.mem x := fun x h1 h2 => by
    rw [hfr5 x (by omega) (by omega) (Or.inl h2), hflagaway x (by omega), h3mem]
    exact hlow2 x h1 h2
  have hLEN7 : S7.mem (b + 3 * m) = M := by
    rw [m75 _ (by omega) (by omega), hlow5 _ (by omega) (by omega)]
  -- step 8: `r201 := mem LEN`
  have t8 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S7) (r := 201)
    (e := .load (.const (b + 3 * m))) (v := M) (by simp [Expr.eval, hLEN7]; omega)
  refine triple_cost_mono (triple_seq t8 (Boruvka.lift (B := 340 * M + 600)
    fun S8 hS8 => ?_)) (by simp only [Expr.size]; omega)
  have h8mem : S8.mem = S7.mem := by rw [hS8]
  have h8r : S8.rmem = S7.rmem := by rw [hS8]
  have h8pos : S8.pos = S7.pos := by rw [hS8]
  have h8201 : S8.regs 201 = M := by rw [hS8]; simp
  -- the node list in `S8` is the original one
  have hL8 : listAt S8.mem b M = listAt S0.mem b M := by
    rw [h8mem]; exact listAt_eq_of fun x hx1 hx2 => by
      rw [m75 x (by omega) (by omega)]; exact hlow5 x (by omega) (by omega)
  have hR8 : RepL G B Y Lb (listAt S8.mem b M) := by rw [hL8]; exact hR
  -- the flags in `S8`
  have hfl8 : ∀ e : Fin m, (∃ t ∈ listAt S8.mem b M, t.2.2 = e.val) →
      S8.mem (b + 6 * m + 1 + e) = if e ∈ sel then 1 else 0 := by
    intro e ⟨t, ht, hte⟩
    have he := e.2
    rw [h8mem, m75 _ (by omega) (by omega), hfl5 e]
    split_ifs with hs
    · rfl
    · rw [h4mem]
      have ht3 : t ∈ listAt S3.mem b M := by rw [hL3, ← hL8]; exact ht
      rw [← hte]; exact KKTNode16.setMem_of_mem ht3
  -- step 9: the selected list
  have hkey8 : ∀ j < M, KKTNode.keyOf S8.mem b 56 j < m := fun j hj => by
    rw [keyOf_eq]; exact hR8.idlt _ (KKTNode.entry_mem_listAt hj)
  have t9 := KKTNode19.selListR_triple (w := w) (p := p) (ω := ω) (L := b)
    (FL := b + 6 * m + 1) (O := b + 10 * m + 3) (M := M) S8 h8201 (by omega) (by omega)
    (Or.inl (by omega)) (fun j hj => by have := hkey8 j hj; omega)
    (fun j hj => Or.inl (by have := hkey8 j hj; omega))
    (fun j hj => by
      unfold KKTNode.kbOf
      have h1 := hkey8 j hj
      have h1' : (entry S8.mem b j).2.2 < m := by rw [← keyOf_eq]; exact h1
      have := hfl8 ⟨_, h1'⟩ ⟨entry S8.mem b j, KKTNode.entry_mem_listAt hj, rfl⟩
      simp only at this
      rw [keyOf_eq, this]; split_ifs <;> omega)
  refine triple_cost_mono (triple_seq t9 (Boruvka.lift (B := 190 * M + 560)
    fun S9 hS9 => ?_)) (by omega)
  obtain ⟨hlist9, hcl9, hfr9, hr9, hpos9⟩ := hS9
  set Ms := S9.regs 57 with hMs
  have hidsel : IdList sel (KKTNode16.selOf S8.mem b (b + 6 * m + 1) M) :=
    selOf_idList hR8 hfl8 fun e he => msfOf_listed hR8 (KKTRec.boruvka2Sel_subset hw hd he)
  have hMsm : Ms ≤ m := by
    have := hidsel.length_le
    rw [← hlist9, listAt_len] at this; exact this
  -- memory of `S9` outside the selected region and the flags
  have m98 : ∀ x, x < b + 6 * m + 1 ∨ (b + 7 * m + 1 ≤ x ∧ x < b + 10 * m + 3) →
      S9.mem x = S8.mem x := fun x hx => by
    refine hfr9 x (Or.inl (by omega)) fun t ht hxe => ?_
    have := hidsel.2.1 t ht
    omega
  -- step 10: store the selected length at `SLEN`
  have t10 := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S9)
    (a := .const (b + 16 * m + 3)) (e := .reg 57) (x := b + 16 * m + 3) (v := Ms)
    (by simp [Expr.eval]; omega) (by simp [Expr.eval, hMs])
  refine triple_cost_mono (triple_seq t10 (Boruvka.lift (B := 190 * M + 550)
    fun S10 hS10 => ?_)) (by simp only [Expr.size]; omega)
  have h10mem : S10.mem = Function.update S9.mem (b + 16 * m + 3) Ms := by rw [hS10]
  have h10r : S10.rmem = S9.rmem := by rw [hS10]
  have h10pos : S10.pos = S9.pos := by rw [hS10]
  have hCLEN10 : S10.mem (b + 10 * m + 2) = M₂ := by
    rw [h10mem, Function.update_of_ne (by omega), m98 _ (Or.inr (by omega)), h8mem, h7mem,
      Function.update_self]
  -- step 11: `r201 := mem CLEN`
  have t11 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S10) (r := 201)
    (e := .load (.const (b + 10 * m + 2))) (v := M₂) (by simp [Expr.eval, hCLEN10]; omega)
  refine triple_cost_mono (triple_seq t11 (Boruvka.lift (B := 190 * M + 540)
    fun S11 hS11 => ?_)) (by simp only [Expr.size]; omega)
  have h11mem : S11.mem = S10.mem := by rw [hS11]
  have h11r : S11.rmem = S10.rmem := by rw [hS11]
  have h11pos : S11.pos = S10.pos := by rw [hS11]
  have h11201 : S11.regs 201 = M₂ := by rw [hS11]; simp
  -- the child list in `S11`
  have m115 : ∀ x, (x < b + 6 * m + 1 ∨ (b + 7 * m + 2 ≤ x ∧ x < b + 10 * m + 2)) →
      S11.mem x = S5.mem x := fun x hx => by
    rw [h11mem, h10mem, Function.update_of_ne (by omega), m98 x (by omega), h8mem,
      m75 x (by omega) (by omega)]
  have hCH11 : listAt S11.mem (b + 7 * m + 2) M₂ = listAt S5.mem (b + 7 * m + 2) M₂ :=
    listAt_eq_of fun x hx1 hx2 => m115 x (Or.inr ⟨hx1, by omega⟩)
  have hrep11 : RepL G (B ∪ sel) (Y \ sel) L' (listAt S11.mem (b + 7 * m + 2) M₂) := by
    rw [hCH11]; exact hrep5
  -- step 12: the sample
  have t12 := KKTNode.sampListR_triple (w := w) (p := p) (ω := ω) (L := b + 7 * m + 2)
    (O := b + 16 * m + 4) (M := M₂) S11 h11201 (by omega) (by omega) (Or.inl (by omega))
  refine triple_cost_mono (triple_seq (KKTNode14.triple_norm t12 fun _ _ h => h.1.1)
    (Boruvka.lift (B := 3) fun S12 hS12 => ?_)) (by omega)
  obtain ⟨⟨-, h57₁₂, hlist12, hfr12, hr12, hpos12⟩, -, -⟩ := hS12
  have hlenM : S12.regs 57 ≤ M₂ := by
    rw [h57₁₂]
    have := (KKTNode.sampL_sublist ω S11.pos S11.mem (b + 7 * m + 2) M₂).length_le
    rw [listAt_len] at this
    exact this
  set len := S12.regs 57 with hlen
  -- step 13: store the sample length
  have t13 := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S12)
    (a := .const (b + 16 * m + 4 + 3 * m)) (e := .reg 57) (x := b + 16 * m + 4 + 3 * m)
    (v := len) (by simp [Expr.eval]; omega) (by simp [Expr.eval, hlen])
  refine triple_conseq t13 (fun _ h => h) (fun o st hst => ?_) (by simp only [Expr.size]; omega)
  obtain ⟨ho, hstF⟩ := hst
  have hmF : st.mem = Function.update S12.mem (b + 16 * m + 4 + 3 * m) len := by rw [hstF]
  have hrF : st.rmem = S12.rmem := by rw [hstF]
  -- final facts
  set S := KKTNode.sampSet m ω S11.pos S11.mem (b + 7 * m + 2) M₂ with hSdef
  obtain ⟨hrepS, hSY⟩ := KKTNode.sample_rep ω S11.pos S11.mem (b + 7 * m + 2) M₂ hrep11
  have mem13 : ∀ x, x ≠ b + 16 * m + 4 + 3 * m → st.mem x = S12.mem x :=
    fun x hx => by rw [hmF]; exact Function.update_of_ne hx _ _
  have memX : st.mem (b + 16 * m + 4 + 3 * m) = len := by rw [hmF]; exact Function.update_self ..
  have low12 : ∀ x, x < b + 16 * m + 4 → S12.mem x = S11.mem x :=
    fun x hx => hfr12 x (Or.inl hx)
  -- the frame
  have hfrF : Fr2 m k ℓ S0 st := by
    refine ⟨fun x hx1 hx2 => ?_, fun x hx => ?_⟩
    · rw [mem13 _ (by omega), low12 _ (by omega), m115 x (Or.inl (by omega))]
      exact hlow5 x hx1 (by omega)
    · rw [hrF, hr12, h11r, h10r, hr9, h8r, h7r, hr5 _ (by omega), h4r, h3r, hr2, h1r]
  have hglobF := glob_of_fr hk hfrF hG
  have hp11 : S11.pos = S0.pos := by
    rw [h11pos, h10pos, hpos9, h8pos, h7pos, hpos5, h4pos, h3pos', hpos2, h1pos]
  have hcF : st.mem (b + 10 * m + 2) = M₂ := by
    rw [mem13 _ (by omega), low12 _ (by omega), h11mem]; exact hCLEN10
  refine ⟨ho, ?_, ⟨⟨L', ?_, ?_⟩, ?_, ?_, hglobF, KKTNode13.rank_child hrk subset_rfl⟩,
    ⟨S, hSY, ?_, ⟨⟨L', ?_, ?_⟩, hglobF, KKTNode13.rank_child hrk hSY⟩⟩, hfrF, ?_, ?_, ?_, ?_, ?_⟩
  · -- the selected list
    simp only [Sel2, SL, SLEN]
    have hSLEN : st.mem (b + 16 * m + 3) = Ms := by
      rw [mem13 _ (by omega), low12 _ (by omega), h11mem, h10mem, Function.update_self]
    rw [hSLEN, listAt_eq_of (m2 := S9.mem) (fun x hx1 hx2 => by
      rw [mem13 _ (by omega), low12 _ (by omega), h11mem, h10mem,
        Function.update_of_ne (by omega)]), hlist9]
    exact hidsel
  · -- the child list
    simp only [CH, CLEN]
    have hc : st.mem (b + 10 * m + 2) = M₂ := by
      rw [mem13 _ (by omega), low12 _ (by omega), h11mem]; exact hCLEN10
    rw [hc, listAt_eq_of (m2 := S11.mem) (fun x hx1 hx2 => by
      rw [mem13 _ (by omega), low12 _ (by omega)])]
    exact hrep11
  · simp only [CH, CLEN, NC]
    have hc : st.mem (b + 10 * m + 2) = M₂ := by
      rw [mem13 _ (by omega), low12 _ (by omega), h11mem]; exact hCLEN10
    have hnc : st.mem (b + 7 * m + 1) = n' := by
      rw [mem13 _ (by omega), low12 _ (by omega), h11mem, h10mem, Function.update_of_ne (by omega),
        m98 _ (Or.inr (by omega)), h8mem, h7mem, Function.update_of_ne (by omega), h6mem,
        Function.update_self]
    rw [hc, hnc, listAt_eq_of (m2 := S5.mem) (fun x hx1 hx2 => by
      rw [mem13 _ (by omega), low12 _ (by omega)]
      exact m115 x (Or.inr ⟨hx1, by omega⟩))]
    exact hlt5
  · simp only [NC]
    rw [mem13 _ (by omega), low12 _ (by omega), h11mem, h10mem, Function.update_of_ne (by omega),
      m98 _ (Or.inr (by omega)), h8mem, h7mem, Function.update_of_ne (by omega), h6mem,
      Function.update_self]
    exact hn'pos
  · simp only [NC]
    rw [mem13 _ (by omega), low12 _ (by omega), h11mem, h10mem, Function.update_of_ne (by omega),
      m98 _ (Or.inr (by omega)), h8mem, h7mem, Function.update_of_ne (by omega), h6mem,
      Function.update_self]
    exact hn'n
  · intro e
    rw [memX, listAt_eq_of (m2 := S12.mem) (fun x hx1 hx2 => by rw [mem13 _ (by omega)]), hlist12]
    rw [hSdef]
    unfold KKTNode.sampSet KKTNode.idSet KKTNode.sampL
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  · -- the sample list
    simp only [Lst, LEN, bs2_succ]
    rw [memX, listAt_eq_of (m2 := S12.mem) (fun x hx1 hx2 => by
      rw [mem13 _ (by omega)]), hlist12]
    exact hrepS
  · simp only [Lst, LEN, bs2_succ]
    rw [memX, listAt_eq_of (m2 := S12.mem) (fun x hx1 hx2 => by
      rw [mem13 _ (by omega)]), hlist12]
    refine ListLT.sublist (fun t ht => ?_) (KKTNode.sampL_sublist ω S11.pos S11.mem _ M₂)
    rw [hCH11] at ht
    exact ⟨lt_of_lt_of_le (hlt5 t ht).1 hn'n, lt_of_lt_of_le (hlt5 t ht).2 hn'n⟩
  · -- the stream position
    rw [show st.pos = S12.pos by rw [hstF], hpos12, hp11, hcF]
  · -- the child identifiers are a sublist of the node's
    rw [hcF, listAt_eq_of (m2 := S11.mem) (fun x hx1 hx2 => by
      rw [mem13 _ (by omega), low12 _ (by omega)]), hCH11]
    refine hsub5.trans ?_
    rw [hRN4, hcl2]
    refine (KKTNode.compactL_ids_sublist _ _).trans ?_
    rw [h1mem]
  · -- the sample is the coin filter of the child list
    rw [memX, listAt_eq_of (m2 := S12.mem) (fun x hx1 hx2 => by rw [mem13 _ (by omega)]), hlist12,
      hcF, sampL_congr ω S0.pos (m2 := S11.mem) (fun x hx1 hx2 => by
        rw [mem13 _ (by omega), low12 _ (by omega)]), ← hp11]
    rfl
  · rw [mem13 _ (by omega), low12 _ (by omega), h11mem, h10mem, Function.update_of_ne (by omega),
      m98 _ (Or.inr (by omega)), h8mem, h7mem, Function.update_of_ne (by omega), h6mem,
      Function.update_self]
    exact hn'M
  · rw [mem13 _ (by omega), low12 _ (by omega), m115 _ (Or.inl (by omega)),
      hlow5 _ (by omega) (by omega)]

end PreO

end

end ExactMinCut.Model.Programs.KKTNode21

namespace ExactMinCut.Model.Programs.KKTNode22

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTNode20 ExactMinCut.Model.Programs.KKTNode21
open ExactMinCut.Model.Programs.KKTNode (RepL listAt entry ad ListLT)

noncomputable section

section PostLeafO

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar2}

/-- **`post_T2` with the stream position and the length cells.** -/
theorem postO_T2 (hk : KOK2 w n m k) (ω : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ < k.D)
    {B' F : Finset (Fin m)} (hd : Disjoint B' F) (S2 : State) (hsel : Sel2 k ℓ B' S2)
    (hout : Out2 k (ℓ + 1) F S2) :
    Triple w p ω (· = S2) (postS2 m k ℓ)
      (fun o st => o = .normal ∧ Out2 k ℓ (B' ∪ F) st ∧ Fr2 m k ℓ S2 st ∧ st.pos = S2.pos ∧
        st.mem (LEN k.H m ℓ) = S2.mem (LEN k.H m ℓ) ∧
        st.mem (SLEN k.H m ℓ) = S2.mem (SLEN k.H m ℓ) + S2.mem (SLEN k.H m (ℓ + 1)))
      (cpostF (S2.mem (SLEN k.H m (ℓ + 1)))) := by
  have htop := top_lvl2 hk (le_of_lt hℓ)
  simp only [Sel2, Out2, postS2, SL, SLEN, LEN, bs2_succ] at hsel hout htop ⊢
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
  have h4pos : S4.pos = S2.pos := by rw [hS4, hS3]
  have t3 := KKTNode16.appProg_triple (w := w) (p := p) (ω := ω)
    (B := b + 16 * m + 4 + 10 * m + 3) (O := b + 10 * m + 3) (ra := 251) (rb := 252) (ca := ca)
    (cb := cb) S4 (by norm_num) (by norm_num) h4251 h4252 (by omega) (by omega)
    (Or.inr (by omega))
  refine triple_cost_mono (triple_seq t3 (Boruvka.lift (B := 3) fun S5 hS5 => ?_)) (by omega)
  obtain ⟨h5243, hl5, hfr5, hr5, hp5, -⟩ := hS5
  have t4 := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S5) (a := .const (b + 16 * m + 3))
    (e := .reg 243) (x := b + 16 * m + 3) (v := ca + cb) (by simp [Expr.eval]; omega)
    (by simp [Expr.eval, h5243])
  refine triple_conseq t4 (fun _ h => h) (fun o st hst => ?_) (by simp only [Expr.size]; omega)
  obtain ⟨ho, hstF⟩ := hst
  have hmF : st.mem = Function.update S5.mem (b + 16 * m + 3) (ca + cb) := by rw [hstF]
  have hrF : st.rmem = S5.rmem := by rw [hstF]
  refine ⟨ho, ?_, ⟨fun x hx1 hx2 => ?_, fun x _ => by rw [hrF, hr5, h4r]⟩,
    (congrArg State.pos hstF).trans (hp5.trans h4pos), ?_, by rw [hmF, Function.update_self]⟩
  · rw [hmF, Function.update_self, listAt_eq_of (m2 := S5.mem)
      (fun x _ hx => Function.update_of_ne (by omega) _ _), hl5, h4mem]
    exact IdList.append hsel hout hd
  · rw [hmF, Function.update_of_ne (by omega), hfr5 x (Or.inl (by omega)), h4mem]
  · rw [hmF, Function.update_of_ne (by omega), hfr5 _ (Or.inl (by omega)), h4mem]

/-- **`leaf_T2` with the stream position and the length cells.** -/
theorem leafO_T2 (hk : KOK2 w n m k) (hD : (n : ℝ) < 4 ^ k.D) {G : Multigraph (Fin n) (Fin m)}
    {wt : Fin m → ℝ} (ω : ℕ → Bool) {B Y : Finset (Fin m)} (S0 : State)
    (hI : In2 G wt k k.D B Y S0) :
    Triple w p ω (· = S0) (leafS2 m k k.D)
      (fun o st => o = .normal ∧ Out2 k k.D (KKTRec.msfOf G wt B Y) st ∧ Fr2 m k k.D S0 st ∧
        st.pos = S0.pos ∧ st.mem (LEN k.H m k.D) = S0.mem (LEN k.H m k.D) ∧
        st.mem (SLEN k.H m k.D) = 0) 3 := by
  have hemp : KKTRec.msfOf G wt B Y = ∅ := KKTNode13.msfOf_empty_of_rank hI.2.2 hD
  rw [hemp]
  have htop := top_lvl2 hk (le_refl k.D)
  unfold Sz2 at htop
  have hw2 := hk.hw2
  simp only [Out2, leafS2, SL, SLEN, LEN]
  have t := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S0)
    (a := .const (bs2 k.H m k.D + 16 * m + 3)) (e := .const 0)
    (x := bs2 k.H m k.D + 16 * m + 3) (v := 0) (by simp [Expr.eval]; omega)
    (by simp only [Expr.eval]; split_ifs <;> first | rfl | omega)
  refine triple_conseq t (fun _ h => h) (fun o st hst => ?_) (by simp only [Expr.size]; omega)
  obtain ⟨ho, hstF⟩ := hst
  have hmF : st.mem = Function.update S0.mem (bs2 k.H m k.D + 16 * m + 3) 0 := by rw [hstF]
  refine ⟨ho, ?_, ⟨fun x _ hx => ?_, fun x _ => by rw [hstF]⟩, by rw [hstF],
    by rw [hmF, Function.update_of_ne (by omega)], by rw [hmF, Function.update_self]⟩
  · rw [hmF, Function.update_self]
    simp only [listAt, List.ofFn_zero]
    exact IdList.nil
  · rw [hmF, Function.update_of_ne (by omega)]

end PostLeafO

end

end ExactMinCut.Model.Programs.KKTNode22

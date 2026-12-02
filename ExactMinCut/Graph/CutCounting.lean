import Mathlib
import ExactMinCut.Graph.Components
import ExactMinCut.Section08.ForestCount

/-!
# Weighted cut counting (Karger)

Paper reference: §6.2, "For every real `a` at least one, the weighted cut-counting theorem bounds
the number of cuts of capacity at most `a` times the minimum by `n^{2a}` [10]."

**Statement proved (`cut_counting`).** For a multigraph with nonnegative capacities and minimum
cut `λ > 0`, every real `a ≥ 1`, and every vertex `v₀`, the number of cuts (counted by their shore
avoiding `v₀`, i.e. unordered cuts) of capacity at most `aλ` is at most `n^{2a}`.
(`cut_counting_ordered`: counting both shores, at most `2 n^{2a}`.)

**Proof (a deterministic form of Karger's contraction argument).** A partition is given by the
components of an edge set `F`; a cut is *respected* if no edge of `F` crosses it. For `k` parts and
`x = 2a ≤ r < k`, averaging over crossing edges with weights `c_e` shows some crossing edge is
avoided by at least a `1 − x/k` fraction of the respected cuts of capacity `≤ aλ`
(`exists_good_edge`: the crossing capacity is `W ≥ kλ/2`). Contracting it and inducting gives
`#cuts ≤ (2^{r−1} − 1) ∏_{j=r+1}^{n} j/(j−x)` (`count_le`), where `2^{r−1} − 1` counts the
respected shores avoiding `v₀` with `r` parts (`card_resp_le`). With `r = ⌈x⌉`, Bernoulli's
inequality gives `∏ j/(j−x) ≤ C(n,r)^{x/r} ≤ (n^r/r!)^{x/r}`, and `(2^{r−1}−1)^r ≤ (r!)^{r−1}`.
-/

namespace ExactMinCut.Graph

open Finset Classical ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E)

/-- With at least two components, `λ c ≤ 2W`. -/
theorem crossCap_ge_of_two_le {F : Finset E} (h2 : 2 ≤ compCount G F) :
    G.minCut * compCount G F ≤ 2 * crossCap G F := by
  rw [← sum_cutCap_comps]
  have hsum : ∑ _C ∈ comps G F, G.minCut ≤ ∑ C ∈ comps G F, G.cutCap C :=
    Finset.sum_le_sum fun C hC => G.minCut_le (isCut_of_mem_comps G h2 hC)
  rw [sum_const, nsmul_eq_mul] at hsum
  unfold compCount; linarith

/-- `S` is respected by the partition of `F` (no edge of `F` crosses it). -/
def Resp (F : Finset E) (S : Finset V) : Prop := ∀ e ∈ F, ¬G.Crosses S e

variable {G}

lemma not_joined_of_crosses {F : Finset E} {S : Finset V} (h : Resp G F S) {e : E}
    (he : G.Crosses S e) : ¬G.Joined F (G.ends e).1 (G.ends e).2 :=
  fun hj => he (propext (side_of_joined G h hj))

lemma mem_iff_comp_subset {F : Finset E} {S : Finset V} (h : Resp G F S) (x : V) :
    x ∈ S ↔ comp G F x ⊆ S := by
  constructor
  · intro hx y hy
    exact (side_of_joined G h (mem_comp.1 hy)).1 hx
  · intro hsub; exact hsub (self_mem_comp F x)

/-- **Base count.** Respected nonempty shores avoiding `v₀` number at most `2^{c−1} − 1`. -/
theorem card_resp_le (F : Finset E) (v0 : V) (C : Finset (Finset V))
    (hC : ∀ S ∈ C, S.Nonempty ∧ v0 ∉ S ∧ Resp G F S) :
    C.card + 1 ≤ 2 ^ (compCount G F - 1) := by
  set φ : Finset V → Finset (Finset V) := fun S => (comps G F).filter (· ⊆ S)
  set tgt := ((comps G F).erase (comp G F v0)).powerset.erase ∅
  have hmaps : ∀ S ∈ C, φ S ∈ tgt := by
    intro S hS
    obtain ⟨⟨x, hx⟩, hv0, hR⟩ := hC S hS
    refine mem_erase.2 ⟨?_, mem_powerset.2 fun D hD => ?_⟩
    · intro h
      have : comp G F x ∈ φ S :=
        mem_filter.2 ⟨mem_comps.2 ⟨x, rfl⟩, (mem_iff_comp_subset hR x).1 hx⟩
      rw [h] at this; simp at this
    · obtain ⟨hD, hsub⟩ := mem_filter.1 hD
      refine mem_erase.2 ⟨fun h => hv0 ?_, hD⟩
      rw [h] at hsub; exact hsub (self_mem_comp F v0)
  have hinj : Set.InjOn φ C := by
    intro S hS T hT h
    ext x
    have hS' := mem_iff_comp_subset (hC S hS).2.2 x
    have hT' := mem_iff_comp_subset (hC T hT).2.2 x
    have hx : comp G F x ∈ comps G F := mem_comps.2 ⟨x, rfl⟩
    have h1 : comp G F x ⊆ S ↔ comp G F x ∈ φ S := by simp [φ, hx]
    have h2 : comp G F x ⊆ T ↔ comp G F x ∈ φ T := by simp [φ, hx]
    rw [hS', hT', h1, h2, h]
  have hcard := card_le_card_of_injOn φ hmaps hinj
  have hv0 : comp G F v0 ∈ comps G F := mem_comps.2 ⟨v0, rfl⟩
  rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, card_erase_of_mem hv0] at hcard
  have : 1 ≤ 2 ^ ((comps G F).card - 1) := Nat.one_le_two_pow
  unfold compCount
  omega

/-- **Averaging step.** Some crossing edge is avoided by at least a `1 − 2a/c` fraction of the
respected cuts of capacity at most `aλ`. -/
theorem exists_good_edge (hlam : 0 < G.minCut) {F : Finset E} (h2 : 2 ≤ compCount G F) {a : ℝ}
    (ha : 0 ≤ a) (C : Finset (Finset V)) (hC : ∀ S ∈ C, Resp G F S ∧ G.cutCap S ≤ a * G.minCut) :
    ∃ e, ¬G.Joined F (G.ends e).1 (G.ends e).2 ∧
      (C.card : ℝ) * (1 - 2 * a / compCount G F) ≤ ((C.filter fun S => ¬G.Crosses S e).card : ℝ) := by
  set X := univ.filter fun e => ¬G.Joined F (G.ends e).1 (G.ends e).2
  set W := crossCap G F
  set c : ℝ := (compCount G F : ℝ)
  have hc2 : (2 : ℝ) ≤ c := by simp only [c]; exact_mod_cast h2
  have hW := crossCap_ge_of_two_le G h2
  have hWpos : 0 < W := by nlinarith
  set N : E → ℝ := fun e => ((C.filter fun S => ¬G.Crosses S e).card : ℝ)
  -- `∑_e c_e N_e = ∑_S (W − c(δS))`
  have hid : ∑ e ∈ X, G.cap e * N e = ∑ S ∈ C, (W - G.cutCap S) := by
    have hN : ∀ e, N e = ∑ S ∈ C, if ¬G.Crosses S e then (1 : ℝ) else 0 := by
      intro e; simp only [N]; rw [sum_boole]
    simp_rw [hN, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S hS => ?_
    have hbd : X.filter (fun e => G.Crosses S e) = G.boundary S := by
      ext e
      simp only [X, Multigraph.boundary, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨not_joined_of_crosses (hC S hS).1 h, h⟩⟩
    have hsplit := sum_filter_add_sum_filter_not X (fun e => G.Crosses S e) G.cap
    rw [hbd] at hsplit
    have : ∑ e ∈ X, G.cap e * (if ¬G.Crosses S e then (1 : ℝ) else 0) =
        ∑ e ∈ X.filter (fun e => ¬G.Crosses S e), G.cap e := by
      rw [sum_filter (s := X) (p := fun e => ¬G.Crosses S e)]; refine sum_congr rfl fun e _ => ?_; split_ifs <;> simp
    rw [this]
    simp only [W, crossCap, Multigraph.capOf, Multigraph.cutCap] at hsplit ⊢
    linarith
  have hlow : (C.card : ℝ) * (W * (1 - 2 * a / c)) ≤ ∑ S ∈ C, (W - G.cutCap S) := by
    have hterm : ∀ S ∈ C, W * (1 - 2 * a / c) ≤ W - G.cutCap S := by
      intro S hS
      have h1 := (hC S hS).2
      have hcpos : 0 < c := by linarith
      have : a * G.minCut ≤ W * (2 * a / c) := by
        rw [mul_div_assoc', le_div_iff₀ hcpos]
        nlinarith
      nlinarith
    calc (C.card : ℝ) * (W * (1 - 2 * a / c)) = ∑ _S ∈ C, W * (1 - 2 * a / c) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hterm
  by_contra hno
  push Not at hno
  set M := (C.card : ℝ) * (1 - 2 * a / c)
  have hlt : ∀ e ∈ X, N e < M := fun e he => hno e (mem_filter.1 he).2
  -- some crossing edge has positive capacity
  obtain ⟨e0, he0, hpos⟩ : ∃ e ∈ X, 0 < G.cap e := by
    by_contra h; push Not at h
    have : W ≤ 0 := by
      simp only [W, crossCap, Multigraph.capOf]
      exact sum_nonpos fun e he => h e he
    linarith
  have hstrict : ∑ e ∈ X, G.cap e * N e < ∑ e ∈ X, G.cap e * M := by
    refine sum_lt_sum (fun e he => mul_le_mul_of_nonneg_left (hlt e he).le (G.cap_nonneg e))
      ⟨e0, he0, mul_lt_mul_of_pos_left (hlt e0 he0) hpos⟩
  have hWM : ∑ e ∈ X, G.cap e * M = W * M := by
    rw [← sum_mul]; rfl
  rw [hid, hWM] at hstrict
  have : (C.card : ℝ) * (W * (1 - 2 * a / c)) = W * M := by simp only [M]; ring
  linarith

/-- The contraction product `∏_{j=r+1}^{k} j/(j−x)`. -/
def cprod (x : ℝ) (r k : ℕ) : ℝ := ∏ j ∈ Ioc r k, (j : ℝ) / (j - x)

/-- **Inductive count.** -/
theorem count_le (hlam : 0 < G.minCut) {a : ℝ} (ha : 0 ≤ a) {r : ℕ} (hr : 1 ≤ r)
    (hxr : 2 * a ≤ r) (v0 : V) (k : ℕ) (hk : r ≤ k) :
    ∀ F : Finset E, compCount G F = k → ∀ C : Finset (Finset V),
      (∀ S ∈ C, S.Nonempty ∧ v0 ∉ S ∧ Resp G F S ∧ G.cutCap S ≤ a * G.minCut) →
      (C.card : ℝ) ≤ (2 ^ (r - 1) - 1) * cprod (2 * a) r k := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro F hF C hC
    have := card_resp_le F v0 C fun S hS => ⟨(hC S hS).1, (hC S hS).2.1, (hC S hS).2.2.1⟩
    rw [hF] at this
    simp only [cprod, Ioc_self, prod_empty, mul_one]
    have h1 : ((C.card + 1 : ℕ) : ℝ) ≤ ((2 ^ (r - 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h1
    linarith
  | succ k hk ih =>
    intro F hF C hC
    have h2 : 2 ≤ compCount G F := by omega
    obtain ⟨e, he, hgood⟩ := exists_good_edge hlam h2 ha C
      fun S hS => ⟨(hC S hS).2.2.1, (hC S hS).2.2.2⟩
    have hcount := compCount_insert_of_not_joined he
    have hF' : compCount G (insert e F) = k := by omega
    set C' := C.filter fun S => ¬G.Crosses S e
    have hC' : ∀ S ∈ C', S.Nonempty ∧ v0 ∉ S ∧ Resp G (insert e F) S ∧
        G.cutCap S ≤ a * G.minCut := by
      intro S hS
      obtain ⟨hS, hne⟩ := mem_filter.1 hS
      obtain ⟨h1, h2, h3, h4⟩ := hC S hS
      refine ⟨h1, h2, fun f hf => ?_, h4⟩
      rcases mem_insert.1 hf with rfl | hf
      · exact hne
      · exact h3 f hf
    have hih := ih (insert e F) hF' C' hC'
    rw [hF] at hgood
    have hkpos : (0 : ℝ) < (k + 1 : ℕ) - 2 * a := by
      have : ((r : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      push_cast; linarith
    have hfac : (0 : ℝ) < 1 - 2 * a / ((k + 1 : ℕ) : ℝ) := by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [sub_pos, div_lt_one hk1]; linarith
    have hprod : cprod (2 * a) r (k + 1) =
        cprod (2 * a) r k * (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - 2 * a)) := by
      unfold cprod; rw [prod_Ioc_succ_top hk]
    rw [hprod]
    have hB : (0 : ℝ) ≤ 2 ^ (r - 1) - 1 := by
      have : (1 : ℝ) ≤ 2 ^ (r - 1) := one_le_pow₀ (by norm_num)
      linarith
    have hcomb : (C.card : ℝ) * (1 - 2 * a / ((k + 1 : ℕ) : ℝ)) ≤
        (2 ^ (r - 1) - 1) * cprod (2 * a) r k := hgood.trans hih
    have heq : 1 - 2 * a / ((k + 1 : ℕ) : ℝ) =
        (((k + 1 : ℕ) : ℝ) - 2 * a) / ((k + 1 : ℕ) : ℝ) := by
      field_simp
    rw [heq] at hcomb
    set K : ℝ := ((k + 1 : ℕ) : ℝ)
    have hK : 0 < K := by positivity
    have h1 : (C.card : ℝ) * (K - 2 * a) ≤ (2 ^ (r - 1) - 1) * cprod (2 * a) r k * K := by
      rw [mul_div_assoc', div_le_iff₀ hK] at hcomb
      linarith
    rw [← mul_assoc, mul_div_assoc', le_div_iff₀ hkpos]
    linarith

/-! ### The analytic bound -/

lemma prod_rpow_of_nonneg' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (t : ℝ) : ∏ i ∈ s, f i ^ t = (∏ i ∈ s, f i) ^ t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ih fun j hj => hf j (mem_insert_of_mem hj),
      Real.mul_rpow (hf i (mem_insert_self i s)) (prod_nonneg fun j hj => hf j (mem_insert_of_mem hj))]

/-- `∏_{j=r+1}^{n} j/(j−r) = C(n,r)`. -/
lemma prod_choose (r : ℕ) : ∀ n, r ≤ n → ∏ j ∈ Ioc r n, (j : ℝ) / (j - r) = (n.choose r : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [prod_Ioc_succ_top hn, ih]
    have h := Nat.choose_mul_succ_eq n r
    have hrn : (r : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - r := by push_cast; linarith
    have hcast : ((n.choose r * (n + 1) : ℕ) : ℝ) = (((n + 1).choose r * (n + 1 - r) : ℕ) : ℝ) := by
      rw [h]
    push_cast [Nat.cast_sub (by omega : r ≤ n + 1)] at hcast
    rw [mul_div_assoc', div_eq_iff hpos.ne']
    push_cast
    linear_combination hcast

/-- Bernoulli: `j/(j−x) ≤ (j/(j−r))^{x/r}` for `0 < x ≤ r < j`. -/
lemma term_le {x r j : ℝ} (hx : 0 < x) (hxr : x ≤ r) (hrj : r < j) :
    j / (j - x) ≤ (j / (j - r)) ^ (x / r) := by
  have hr : 0 < r := by linarith
  have hj : 0 < j := by linarith
  have ht0 : 0 ≤ x / r := by positivity
  have ht1 : x / r ≤ 1 := (div_le_one hr).2 hxr
  have hs : -1 ≤ -(r / j) := by
    rw [neg_le_neg_iff, div_le_one hj]; linarith
  have hb := rpow_one_add_le_one_add_mul_self hs ht0 ht1
  have e1 : 1 + -(r / j) = (j - r) / j := by field_simp; ring
  have e2 : 1 + x / r * -(r / j) = (j - x) / j := by field_simp; ring
  rw [e1, e2] at hb
  have hpos : 0 < ((j - r) / j) ^ (x / r) :=
    Real.rpow_pos_of_pos (div_pos (by linarith) hj) _
  calc j / (j - x) = ((j - x) / j)⁻¹ := by rw [inv_div]
    _ ≤ (((j - r) / j) ^ (x / r))⁻¹ := inv_anti₀ hpos hb
    _ = (j / (j - r)) ^ (x / r) := by
        rw [← Real.inv_rpow (div_pos (by linarith) hj).le, inv_div]

lemma cprod_le {x : ℝ} {r n : ℕ} (hx : 0 < x) (hxr : x ≤ r) (hrn : r ≤ n) :
    cprod x r n ≤ (n.choose r : ℝ) ^ (x / r) := by
  unfold cprod
  rw [← prod_choose r n hrn, ← prod_rpow_of_nonneg']
  · refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
    · have : (r : ℝ) < j := by exact_mod_cast (mem_Ioc.1 hj).1
      exact div_nonneg (by positivity) (by linarith)
    · exact term_le hx hxr (by exact_mod_cast (mem_Ioc.1 hj).1)
  · intro j hj
    have : (r : ℝ) < j := by exact_mod_cast (mem_Ioc.1 hj).1
    exact div_nonneg (by positivity) (by linarith)

lemma two_pow_le_factorial (r : ℕ) (h : 4 ≤ r) : 2 ^ r ≤ r.factorial := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith

lemma key_nat (r : ℕ) (hr : 1 ≤ r) : (2 ^ (r - 1) - 1) ^ r ≤ r.factorial ^ (r - 1) := by
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · calc (2 ^ (r - 1) - 1) ^ r ≤ (2 ^ (r - 1)) ^ r := Nat.pow_le_pow_left (Nat.sub_le _ _) r
      _ = (2 ^ r) ^ (r - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ r.factorial ^ (r - 1) := Nat.pow_le_pow_left (two_pow_le_factorial r h) _

lemma B_le {x : ℝ} {r : ℕ} (hr : 1 ≤ r) (hx : (r : ℝ) - 1 ≤ x) :
    (2 : ℝ) ^ (r - 1) - 1 ≤ (r.factorial : ℝ) ^ (x / r) := by
  have hBnat : ((2 ^ (r - 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (r - 1) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [← hBnat]
  set B : ℝ := ((2 ^ (r - 1) - 1 : ℕ) : ℝ)
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hF1 : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
  have hnat : B ^ r ≤ (r.factorial : ℝ) ^ (r - 1) := by
    have := key_nat r hr
    simp only [B]; exact_mod_cast this
  have hr0 : r ≠ 0 := by omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  calc B = (B ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hB0 hr0).symm
    _ ≤ ((r.factorial : ℝ) ^ (r - 1)) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hB0 _) hnat (inv_nonneg.2 hrpos.le)
    _ = (r.factorial : ℝ) ^ (((r - 1 : ℕ) : ℝ) * (r : ℝ)⁻¹) := by
        rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ (r.factorial : ℝ) ^ (x / r) := by
        apply Real.rpow_le_rpow_of_exponent_le hF1
        rw [Nat.cast_sub hr, ← div_eq_mul_inv]
        push_cast
        exact div_le_div_of_nonneg_right hx hrpos.le

lemma two_le_card_of_minCut_pos (hlam : 0 < G.minCut) : 2 ≤ Fintype.card V := by
  by_contra h
  push Not at h
  have hno : ¬(Multigraph.cuts (V := V)).Nonempty := by
    rintro ⟨S, hS⟩
    simp only [Multigraph.cuts, mem_filter, mem_univ, true_and] at hS
    obtain ⟨hne, hS⟩ := hS
    apply hS
    apply eq_univ_of_card
    have := card_pos.2 hne
    have := card_le_univ S
    omega
  have : G.minCut = 0 := by unfold Multigraph.minCut; rw [dite_eq_right hno]
  linarith

/-- **Weighted cut counting (Karger).** For `a ≥ 1`, the cuts of capacity at most `aλ`, counted
by their shore avoiding a fixed vertex `v₀`, number at most `n^{2a}`. -/
theorem cut_counting (hlam : 0 < G.minCut) {a : ℝ} (ha : 1 ≤ a) (v0 : V) :
    (((univ : Finset (Finset V)).filter fun S =>
        Multigraph.IsCut S ∧ v0 ∉ S ∧ G.cutCap S ≤ a * G.minCut).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ (2 * a) := by
  set C := (univ : Finset (Finset V)).filter fun S =>
    Multigraph.IsCut S ∧ v0 ∉ S ∧ G.cutCap S ≤ a * G.minCut
  set n := Fintype.card V
  have hn2 := two_le_card_of_minCut_pos hlam
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set r := ⌈2 * a⌉₊
  have hxr : 2 * a ≤ r := Nat.le_ceil _
  have hrx : (r : ℝ) < 2 * a + 1 := Nat.ceil_lt_add_one (by linarith)
  have hr2 : 2 ≤ r := by
    have : (2 : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hC : ∀ S ∈ C, S.Nonempty ∧ v0 ∉ S ∧ Resp G ∅ S ∧ G.cutCap S ≤ a * G.minCut := by
    intro S hS
    obtain ⟨hcut, hv0, hcap⟩ := (mem_filter.1 hS).2
    exact ⟨hcut.1, hv0, fun e he => absurd he (notMem_empty e), hcap⟩
  have hcount0 : compCount G (∅ : Finset E) = n := compCount_empty G
  by_cases hrn : r ≤ n
  · have h1 := count_le hlam (by linarith) (by omega) hxr v0 n hrn ∅ hcount0 C hC
    have h2 := cprod_le (x := 2 * a) (by linarith) hxr hrn
    have h3 := B_le (x := 2 * a) (r := r) (by omega) (by linarith)
    have hc0 : 0 ≤ cprod (2 * a) r n := by
      unfold cprod
      refine prod_nonneg fun j hj => ?_
      have : (r : ℝ) < j := by exact_mod_cast (mem_Ioc.1 hj).1
      exact div_nonneg (by positivity) (by linarith)
    have hdesc : ((r.factorial * n.choose r : ℕ) : ℝ) ≤ (n : ℝ) ^ r := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast Nat.descFactorial_le_pow n r
    have hrpos : (0 : ℝ) < r := by positivity
    calc (C.card : ℝ) ≤ (2 ^ (r - 1) - 1) * cprod (2 * a) r n := h1
      _ ≤ (r.factorial : ℝ) ^ (2 * a / r) * (n.choose r : ℝ) ^ (2 * a / r) :=
          mul_le_mul h3 h2 hc0 (by positivity)
      _ = ((r.factorial * n.choose r : ℕ) : ℝ) ^ (2 * a / r) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; push_cast; ring_nf
      _ ≤ ((n : ℝ) ^ r) ^ (2 * a / r) :=
          Real.rpow_le_rpow (by positivity) hdesc (by positivity)
      _ = (n : ℝ) ^ (2 * a) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; field_simp
  · push Not at hrn
    have hbase := card_resp_le (∅ : Finset E) v0 C fun S hS =>
      ⟨(hC S hS).1, (hC S hS).2.1, (hC S hS).2.2.1⟩
    rw [hcount0] at hbase
    have h1 : (C.card : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      have : (C.card : ℝ) + 1 ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hbase
      linarith
    have h2 : (2 : ℝ) ^ (n - 1) ≤ (n : ℝ) ^ (n - 1) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn2) _
    have h3 : (n : ℝ) ^ (n - 1) ≤ (n : ℝ) ^ (2 * a) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hn1
      have : ((n - 1 : ℕ) : ℝ) ≤ (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        have : (n : ℝ) + 1 ≤ r := by exact_mod_cast hrn
        push_cast; linarith
      linarith
    linarith

end

end ExactMinCut.Graph

import Mathlib
import ExactMinCut.Section08.AggStep
import ExactMinCut.Section10.LevelInputs

/-!
# The machine's priority and representative sampling for the aggregated step

Paper reference: §7 (Lemma 7.1: one geometric priority per aggregated pair; Lemma 7.3: one
capacity-proportional representative per pair), §8.2, §4 (Lemma 4.1: the ratio coin).

The aggregated faithful step `AggStep.algOuterAgg` draws `(R, ρ)` from `AggStep.aggLaw`: one
geometric head count per pair and one capacity-proportional original representative per pair, all
independent. This file contains the generic pieces of the machine's sampler for that law: sequential
readers and their product law, and the proportional draw by ratio coins. The pair labelling, the
assembled sampler and the proof that its decoded law is exactly `aggLaw` are **not** yet
formalized.

## Generic readers

* `seqR r i k` reads `k` values, the `j`-th with reader `r (i + j)`; `seqLaw`; `hasLaw_seqR`.
  The existing priority reader is the constant case: `priR_eq_seqR`, `priLaw_eq_seqLaw`.
* `piP N ν`: the product of `N` laws as a law on `Fin N → β`; `piP_apply`: its mass at `v` is
  `∏ i, ν i (v i)`.
* `decL d N r`: the vector `j ↦ r.getD j (d j)` of a list. **`seqLaw_map_decL`**: the sequential law
  read as a vector is the product law.

## The representative sampler (ratio coins)

* `repR' p t`: given candidates `p :: t` with positive weights, flip the ratio coin
  `coinR c_p (c_p + Σ_t c)` (Lemma 4.1, `hasLaw_coinR`); on `true` return `p`, otherwise recurse on
  `t`. `repLaw'` is its law (`hasLaw_repR'`), and **`repLaw'_apply`**: the mass of `a` is
  `(Σ_{(a, c) ∈ p :: t} c) / Σ c`, the proportional draw.
* `repRL`, `repLawL`: the same on a list (`[]` never occurs in use).

-/

namespace ExactMinCut.AggSample

open MeasureTheory ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section08
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section10.LevelInputs
open scoped ENNReal

noncomputable section

/-! ## Generic sequential readers and product laws -/

section Seq

variable {α β : Type}

/-- Read `k` values, the `j`-th with reader `r (i + j)`. -/
def seqR (r : ℕ → Reader α) : ℕ → ℕ → Reader (List α)
  | _, 0 => Reader.pure []
  | i, k + 1 => Reader.bind (r i) fun a => Reader.map (fun l => a :: l) (seqR r (i + 1) k)

/-- The law of `seqR`. -/
def seqLaw (μ : ℕ → PMF α) : ℕ → ℕ → PMF (List α)
  | _, 0 => PMF.pure []
  | i, k + 1 => (μ i).bind fun a => (seqLaw μ (i + 1) k).map fun l => a :: l

theorem hasLaw_seqR [Countable α] {r : ℕ → Reader α} {μ : ℕ → PMF α} :
    ∀ (i k : ℕ), (∀ j < k, (r (i + j)).HasLaw (μ (i + j))) → (seqR r i k).HasLaw (seqLaw μ i k)
  | _, 0, _ => hasLaw_pure []
  | i, k + 1, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    exact hasLaw_bind h0 fun _ => hasLaw_map _ (hasLaw_seqR (i + 1) k fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this)

/-- The priority reader is the constant sequential reader. -/
theorem priR_eq_seqR : ∀ (k i : ℕ), priR k = seqR (fun _ => geomR) i k
  | 0, _ => rfl
  | k + 1, i => by
    show Reader.bind geomR (fun c => Reader.map (fun l => c :: l) (priR k)) = _
    rw [priR_eq_seqR k (i + 1)]
    rfl

theorem priLaw_eq_seqLaw : ∀ (k i : ℕ), priLaw k = seqLaw (fun _ => geomPMF) i k
  | 0, _ => rfl
  | k + 1, i => by
    show geomPMF.bind (fun c => (priLaw k).map fun l => c :: l) = _
    rw [priLaw_eq_seqLaw k (i + 1)]
    rfl

/-- The product of `N` laws, as a law on vectors. -/
def piP : (N : ℕ) → (Fin N → PMF β) → PMF (Fin N → β)
  | 0, _ => PMF.pure fun i => i.elim0
  | N + 1, ν => (ν 0).bind fun b => (piP N fun j => ν j.succ).map (Fin.cons b)

theorem piP_apply : ∀ (N : ℕ) (ν : Fin N → PMF β) (v : Fin N → β),
    piP N ν v = ∏ i, ν i (v i)
  | 0, ν, v => by
    classical
    rw [piP, PMF.pure_apply, ite_eq_left (funext fun i => i.elim0)]
    simp
  | N + 1, ν, v => by
    classical
    rw [piP, PMF.bind_apply, Fin.prod_univ_succ]
    have hm : ∀ b, ((piP N fun j => ν j.succ).map (Fin.cons b)) v =
        if v 0 = b then ∏ i : Fin N, ν i.succ (v i.succ) else 0 := by
      intro b
      rw [PMF.map_apply, tsum_eq_single (Fin.tail v)]
      · by_cases hb : v 0 = b
        · rw [ite_eq_left (by rw [← hb]; exact (Fin.cons_self_tail v).symm), ite_eq_left hb,
            piP_apply N]
          rfl
        · rw [ite_eq_right (fun h => hb (by rw [h]; rfl)), ite_eq_right hb]
      · intro w hw
        rw [ite_eq_right]
        intro h
        apply hw
        rw [h]; rfl
    simp_rw [hm]
    rw [tsum_eq_single (v 0) (fun b hb => by rw [ite_eq_right (Ne.symm hb), mul_zero]), ite_eq_left rfl]

/-- A list read as a vector, entry `j` defaulting to `d j`. -/
def decL {N : ℕ} (d : Fin N → α) (r : List α) : Fin N → α := fun j => r.getD j (d j)

lemma decL_cons {N : ℕ} (d : Fin (N + 1) → α) (a : α) (r : List α) :
    decL d (a :: r) = Fin.cons a (decL (fun j => d j.succ) r) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [decL]
  · simp [decL]

/-- **The sequential law read as a vector is the product law.** -/
theorem seqLaw_map_decL (μ : ℕ → PMF α) :
    ∀ (N i : ℕ) (d : Fin N → α), (seqLaw μ i N).map (decL d) = piP N fun j => μ (i + j)
  | 0, i, d => by
    rw [seqLaw, PMF.pure_map, piP]
    congr 1
    funext j; exact j.elim0
  | N + 1, i, d => by
    rw [seqLaw, PMF.map_bind, piP]
    simp only [Fin.val_zero, Nat.add_zero]
    congr 1
    funext a
    rw [PMF.map_comp]
    have hc : (decL d ∘ fun l => a :: l) = Fin.cons a ∘ decL (fun j => d j.succ) :=
      funext fun l => decL_cons d a l
    rw [hc, ← PMF.map_comp, seqLaw_map_decL μ N (i + 1)]
    congr 2
    funext j
    rw [Fin.val_succ, show i + (j + 1) = i + 1 + j by omega]

/-- The image of a law under precomposition with an equivalence. -/
lemma map_comp_equiv {ι κ : Type} (e : κ ≃ ι) (p : PMF (ι → β)) (x : κ → β) :
    (p.map fun v => v ∘ e) x = p (x ∘ e.symm) := by
  rw [PMF.map_apply, tsum_eq_single (x ∘ e.symm)]
  · rw [ite_eq_left]; funext k; simp
  · intro w hw
    rw [ite_eq_right]
    intro h
    apply hw
    rw [h]; funext i; simp

/-- **Independent product**: binding a law into a pair whose second coordinate is drawn
independently gives the product of the images. -/
lemma bind_pair_apply {γ δ ε ζ : Type} (p : PMF γ) (q : PMF δ) (A : γ → ε) (B : δ → ζ)
    (x : ε) (y : ζ) :
    (p.bind fun l => q.map fun r => (A l, B r)) (x, y) = (p.map A) x * (q.map B) y := by
  classical
  rw [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun l => ?_
  rw [PMF.map_apply, PMF.map_apply]
  by_cases hl : x = A l
  · rw [ite_eq_left hl]
    congr 1
    refine tsum_congr fun r => ?_
    by_cases hr : y = B r
    · rw [ite_eq_left (by rw [hl, hr]), ite_eq_left hr]
    · rw [ite_eq_right (by intro h; exact hr (Prod.ext_iff.1 h).2), ite_eq_right hr]
  · rw [ite_eq_right hl, zero_mul]
    convert mul_zero (p l) using 2
    refine ENNReal.tsum_eq_zero.2 fun r => ?_
    rw [ite_eq_right (by intro h; exact hl (Prod.ext_iff.1 h).1)]

end Seq

/-! ## The representative sampler -/

section Rep

variable {α : Type} [DecidableEq α]

/-- Total weight of a candidate list. -/
def wsum (l : List (α × ℝ)) : ℝ := (l.map Prod.snd).sum

/-- Weight of the candidate `a` in a list. -/
def wsumAt (l : List (α × ℝ)) (a : α) : ℝ := (l.map fun q => if q.1 = a then q.2 else 0).sum

/-- **The proportional draw by ratio coins**: candidates `p :: t`; flip `coinR c_p (c_p + Σ_t c)`;
on `true` return `p`, otherwise draw from `t`. -/
def repR' (p : α × ℝ) : List (α × ℝ) → Reader α
  | [] => Reader.pure p.1
  | q :: t => Reader.bind (coinR p.2 (p.2 + wsum (q :: t))) fun b =>
      if b then Reader.pure p.1 else repR' q t

/-- The law of `repR'`. -/
def repLaw' (p : α × ℝ) : List (α × ℝ) → PMF α
  | [] => PMF.pure p.1
  | q :: t => (bern (ENNReal.ofReal (p.2 / (p.2 + wsum (q :: t))))).bind fun b =>
      if b then PMF.pure p.1 else repLaw' q t

omit [DecidableEq α] in
lemma wsum_pos : ∀ (l : List (α × ℝ)), l ≠ [] → (∀ q ∈ l, 0 < q.2) → 0 < wsum l
  | [], h, _ => absurd rfl h
  | q :: t, _, h => by
    unfold wsum
    rw [List.map_cons, List.sum_cons]
    have h1 := h q (by simp)
    have h2 : 0 ≤ (t.map Prod.snd).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (h y (by simp [hy])).le
    linarith

theorem hasLaw_repR' [Countable α] : ∀ (p : α × ℝ) (t : List (α × ℝ)),
    (∀ q ∈ p :: t, 0 < q.2) → (repR' p t).HasLaw (repLaw' p t)
  | p, [], _ => hasLaw_pure p.1
  | p, q :: t, h => by
    have hp := h p (by simp)
    have hS := wsum_pos (q :: t) (by simp) fun x hx => h x (by simp [hx])
    refine hasLaw_bind (hasLaw_coinR (by linarith) hp.le (by linarith)) fun b => ?_
    cases b
    · exact hasLaw_repR' q t fun x hx => h x (List.mem_cons_of_mem _ hx)
    · exact hasLaw_pure p.1

/-- **The proportional law.** The mass of `a` is its weight over the total weight. -/
theorem repLaw'_apply : ∀ (p : α × ℝ) (t : List (α × ℝ)), (∀ q ∈ p :: t, 0 < q.2) → ∀ a,
    repLaw' p t a = ENNReal.ofReal (wsumAt (p :: t) a / wsum (p :: t))
  | p, [], h, a => by
    have hp := h p (by simp)
    rw [repLaw', PMF.pure_apply]
    simp only [wsumAt, wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases ha : a = p.1
    · rw [ite_eq_left ha, ite_eq_left ha.symm, div_self hp.ne', ENNReal.ofReal_one]
    · rw [ite_eq_right ha, ite_eq_right (Ne.symm ha), zero_div, ENNReal.ofReal_zero]
  | p, q :: t, h, a => by
    have hp := h p (by simp)
    set S := wsum (q :: t) with hSdef
    have hS : 0 < S := wsum_pos (q :: t) (by simp) fun x hx => h x (by simp [hx])
    have hW : 0 < p.2 + S := by linarith
    have hle : ENNReal.ofReal (p.2 / (p.2 + S)) ≤ 1 :=
      ENNReal.ofReal_le_one.2 ((div_le_one hW).2 (by linarith))
    have hIH := repLaw'_apply q t (fun x hx => h x (List.mem_cons_of_mem _ hx)) a
    rw [repLaw', PMF.bind_apply, tsum_fintype, Fintype.sum_bool, bern_true hle, bern_false hle]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [hIH, PMF.pure_apply]
    have hW0 : wsum (p :: q :: t) = p.2 + S := by
      simp [wsum, hSdef, List.map_cons, List.sum_cons]
    have hA0 : wsumAt (p :: q :: t) a = (if p.1 = a then p.2 else 0) + wsumAt (q :: t) a := by
      simp [wsumAt, List.map_cons, List.sum_cons]
    rw [hW0, hA0]
    have hAt : 0 ≤ wsumAt (q :: t) a := by
      unfold wsumAt
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      split_ifs
      · exact (h y (by simp [hy])).le
      · exact le_rfl
    have h1 : 1 - ENNReal.ofReal (p.2 / (p.2 + S)) = ENNReal.ofReal (S / (p.2 + S)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (div_nonneg hp.le hW.le)]
      congr 1
      field_simp
      ring
    rw [h1, ← ENNReal.ofReal_mul (div_nonneg hS.le hW.le)]
    have h2 : S / (p.2 + S) * (wsumAt (q :: t) a / S) = wsumAt (q :: t) a / (p.2 + S) := by
      field_simp
    rw [h2]
    by_cases ha : a = p.1
    · rw [ite_eq_left ha, ite_eq_left ha.symm, mul_one, ← ENNReal.ofReal_add (div_nonneg hp.le hW.le)
        (div_nonneg hAt hW.le), add_div]
    · rw [ite_eq_right ha, ite_eq_right (Ne.symm ha), mul_zero, zero_add, zero_add]

/-- The sampler on a list (the empty list fails; it never occurs in use). -/
def repRL : List (α × ℝ) → Reader α
  | [] => fun _ => none
  | p :: t => repR' p t

/-- The law of `repRL` (on the empty list, the point mass at `d`; never used). -/
def repLawL (d : α) : List (α × ℝ) → PMF α
  | [] => PMF.pure d
  | p :: t => repLaw' p t

lemma hasLaw_repRL [Countable α] (d : α) {l : List (α × ℝ)} (hl : l ≠ [])
    (h : ∀ q ∈ l, 0 < q.2) : (repRL l).HasLaw (repLawL d l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons p t => exact hasLaw_repR' p t h

lemma repLawL_apply (d : α) {l : List (α × ℝ)} (hl : l ≠ []) (h : ∀ q ∈ l, 0 < q.2) (a : α) :
    repLawL d l a = ENNReal.ofReal (wsumAt l a / wsum l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons p t => exact repLaw'_apply p t h a

end Rep

end

end ExactMinCut.AggSample

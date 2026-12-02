import Mathlib
import ExactMinCut.Section06.PrefixBound
import ExactMinCut.Section09.CountSamplerProgram

/-!
# The forest-completion process of §6.3 from fair bits

Paper reference: §6.3: "Use the clipped capacities at `U` and pad their total to `(n−1)U` with a
dummy. … make exactly `(n−1)L` fresh independent choices", each inserted into the first forest
whose endpoints are disconnected (`Section06.ForestCompletion`, law `lawAt G L (certPMF …) t`).

This file implements the choices from fair bits and proves their law.

**Sequential selection** (`selR`). With nonnegative weights `w₀, …, w_{m−1}` of total at most `R`,
scan `j = 0, 1, …`: skip `j` if `w_j = 0`; otherwise flip the exact ratio coin `w_j / R_j`
(`coinR`, Lemma 4.1) with `R_j = R − ∑_{i<j} w_i` (the mass not yet passed); on success return `j`,
otherwise continue. If no index is returned, return the dummy. Then `j` is returned with probability
exactly `w_j / R` (the product `∏_{i<j} (1 − w_i/R_i) · w_j/R_j` telescopes):
* `hasLaw_selR`: the reader has law `selPMF` (recursive form);
* `selPMF_some`: `selPMF 0 ws R (some j) = w_j / R` (closed form);
* `EBits_selR`: it reads at most `2m` fair bits in expectation (each coin reads 2, Lemma 4.1).

**The certificate choice law.** With the pairs listed by `Fintype.equivFin` and `w_j = c_U(e_j)`,
`R = (n−1)U`, the selection, read as a pair or the dummy, has **exactly the law `certPMF`**
(`hasLaw_certR`).

**The process.** `iidR r t` runs `t` independent copies of a reader; `procR` folds the `t` choices
into the forest state with `choose`. **Its law is exactly `lawAt G L (certPMF …) t`**
(`hasLaw_procR`), and it reads at most `2 m t` fair bits in expectation (`EBits_procR`).

**Machine level** (programs of `Model/Machine.lean`, refining the readers above).
* `clipProg` computes the clipped capacities `c_U(e) = max 0 (min U (lo_e + c_e) − lo_e)` from
  `lo_e, c_e` in real memory with real additions, subtractions and comparisons only (`clip_loop`);
  `mulProg` computes `K·U` by `K` additions (`mul_loop`); `certPre` runs both and loads the selection
  registers (`certPre_run`).
* `selProg` implements the sequential selection with the verified ratio-coin program `coinProg`; it
  **refines `selR`** for every number of bits read (`selProg_run`, `selProg_refines`), so its output
  has **exactly** the law `selPMF` (`selProg_law_exact`, via the generic `law_exact`: refinement for
  every bit budget plus finite expected bits), with expected cost `O(m)` (`selProg_cost`).
* `certProg = certPre; selProg` is **one certificate choice**: its output, read as a pair or the
  dummy, has **exactly the law `certPMF`** (`certProg_law`), expected cost `O(m + n)`
  (`certProg_cost`).
* `procProg` prepares once and then makes `t` choices, recording them at `OUT, …, OUT + t − 1`
  (`choice_loop`). **The recorded sequence has exactly the law `iidPMF (certPMF …) t`**
  (`procProg_law`); hence the forest state obtained by folding it with `choose` has **exactly the law
  `lawAt G L (certPMF …) t`** of §6.3 (`procProg_state_law`). Expected cost `O(m t + n)`
  (`procProg_cost`).

**Not covered.** The insertion of each recorded choice into the `L` forests is not done on the
machine (it is the deterministic fold `runChoices`; the verified union-find event programs of
`Section08/UnionFind.lean` implement the same `step`, but are not chained here, and their register
layout overlaps the ratio coin's). The inputs `lo_e` are assumed in real memory in the order
`Fintype.equivFin` (the MA-ordering program `Model/Programs/MAOrder.lean` produces them in its own
layout; that bridge is not written). The cost is `O(m)` per choice (a scan of all pairs), not the
paper's per-choice bound.
-/

namespace ExactMinCut.Section06.ForestProgram

open MeasureTheory ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section05 ExactMinCut.Section08
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.CountSamplerProgram
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Sequential selection -/

/-- Sequential selection from offset `i` with weights `ws` and remaining mass `R`. -/
def selR : ℕ → List ℝ → ℝ → Reader (Option ℕ)
  | _, [], _ => Reader.pure none
  | i, w :: ws, R =>
    if w ≤ 0 then selR (i + 1) ws R
    else Reader.bind (coinR w R) fun b =>
      if b then Reader.pure (some i) else selR (i + 1) ws (R - w)

/-- Its law, in the same recursive form. -/
def selPMF : ℕ → List ℝ → ℝ → PMF (Option ℕ)
  | _, [], _ => PMF.pure none
  | i, w :: ws, R =>
    if w ≤ 0 then selPMF (i + 1) ws R
    else (bern (ENNReal.ofReal (w / R))).bind fun b =>
      if b then PMF.pure (some i) else selPMF (i + 1) ws (R - w)

/-- Valid inputs: nonnegative weights of total at most `R`. -/
def Valid (ws : List ℝ) (R : ℝ) : Prop := (∀ x ∈ ws, 0 ≤ x) ∧ ws.sum ≤ R

lemma Valid.tail {w : ℝ} {ws : List ℝ} {R : ℝ} (h : Valid (w :: ws) R) (_hw : w ≤ 0) :
    Valid ws R := by
  refine ⟨fun x hx => h.1 x (by simp [hx]), ?_⟩
  have h0 := h.1 w (by simp)
  have := h.2; simp only [List.sum_cons] at this; linarith

lemma Valid.sub {w : ℝ} {ws : List ℝ} {R : ℝ} (h : Valid (w :: ws) R) : Valid ws (R - w) := by
  refine ⟨fun x hx => h.1 x (by simp [hx]), ?_⟩
  have := h.2; simp only [List.sum_cons] at this; linarith

lemma Valid.nonneg_sum {ws : List ℝ} {R : ℝ} (h : Valid ws R) : 0 ≤ ws.sum :=
  List.sum_nonneg h.1

lemma Valid.R_nonneg {ws : List ℝ} {R : ℝ} (h : Valid ws R) : 0 ≤ R :=
  h.nonneg_sum.trans h.2

/-- **The selection reader has law `selPMF`.** -/
theorem hasLaw_selR : ∀ (ws : List ℝ) (i : ℕ) (R : ℝ), Valid ws R →
    (selR i ws R).HasLaw (selPMF i ws R)
  | [], i, R, _ => by simpa [selR, selPMF] using hasLaw_pure (none : Option ℕ)
  | w :: ws, i, R, hv => by
    by_cases hw : w ≤ 0
    · simp only [selR, selPMF, hw, ↓reduceIte]
      exact hasLaw_selR ws (i + 1) R (hv.tail hw)
    · simp only [selR, selPMF, hw, ↓reduceIte]
      have hw0 : 0 < w := lt_of_not_ge hw
      have hsum := hv.2
      have hrest := (hv.sub).nonneg_sum
      simp only [List.sum_cons] at hsum
      have hR : 0 < R := by
        have : 0 ≤ ws.sum := List.sum_nonneg fun x hx => hv.1 x (by simp [hx])
        linarith
      have hwR : w ≤ R := by
        have : 0 ≤ ws.sum := List.sum_nonneg fun x hx => hv.1 x (by simp [hx])
        linarith
      refine hasLaw_bind (hasLaw_coinR hR hw0.le hwR) fun b => ?_
      cases b
      · simpa using hasLaw_selR ws (i + 1) (R - w) hv.sub
      · simpa using hasLaw_pure (some i)

lemma selPMF_lt : ∀ (ws : List ℝ) (i : ℕ) (R : ℝ) (k : ℕ), k < i →
    selPMF i ws R (some k) = 0
  | [], i, R, k, hk => by simp [selPMF]
  | w :: ws, i, R, k, hk => by
    by_cases hw : w ≤ 0
    · simp only [selPMF, hw, ↓reduceIte]; exact selPMF_lt ws (i + 1) R k (by omega)
    · simp only [selPMF, hw, ↓reduceIte, PMF.bind_apply, tsum_bool, Bool.false_eq_true]
      have h1 := selPMF_lt ws (i + 1) (R - w) k (by omega)
      have h2 : (PMF.pure (some i)) (some k) = 0 := by
        rw [PMF.pure_apply, ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
      simp [h1, h2]

/-- A weight that is `0` past the end of the list. -/
def wt (ws : List ℝ) (j : ℕ) : ℝ := ws.getD j 0

lemma one_sub_ofReal {a : ℝ} (h0 : 0 ≤ a) (_h1 : a ≤ 1) :
    1 - ENNReal.ofReal a = ENNReal.ofReal (1 - a) := by
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ h0]

/-- **Closed form.** Index `i + j` is returned with probability `w_j / R`. -/
theorem selPMF_some : ∀ (ws : List ℝ) (i : ℕ) (R : ℝ), Valid ws R → ∀ j : ℕ,
    selPMF i ws R (some (i + j)) = ENNReal.ofReal (wt ws j / R)
  | [], i, R, _, j => by simp [selPMF, wt]
  | w :: ws, i, R, hv, j => by
    have hw0 : 0 ≤ w := hv.1 w (by simp)
    by_cases hw : w ≤ 0
    · have hw' : w = 0 := le_antisymm hw hw0
      simp only [selPMF, hw, ↓reduceIte]
      cases j with
      | zero =>
        rw [selPMF_lt ws (i + 1) R _ (by omega)]
        simp [wt, hw']
      | succ j =>
        rw [show i + (j + 1) = (i + 1) + j by ring, selPMF_some ws (i + 1) R (hv.tail hw) j]
        simp [wt]
    · simp only [selPMF, hw, ↓reduceIte, PMF.bind_apply, tsum_bool, Bool.false_eq_true]
      have hwpos : 0 < w := lt_of_not_ge hw
      have hsum := hv.2
      have hrs : 0 ≤ ws.sum := List.sum_nonneg fun x hx => hv.1 x (by simp [hx])
      simp only [List.sum_cons] at hsum
      have hR : 0 < R := by linarith
      have hwR : w / R ≤ 1 := (div_le_one hR).2 (by linarith)
      have hp : ENNReal.ofReal (w / R) ≤ 1 := ENNReal.ofReal_le_one.2 hwR
      rw [bern_true hp, bern_false hp, one_sub_ofReal (div_nonneg hw0 hR.le) hwR]
      cases j with
      | zero =>
        rw [selPMF_lt ws (i + 1) (R - w) (i + 0) (by omega), PMF.pure_apply,
          ite_eq_left_of_eq_true _ _ (eq_true (by simp))]
        simp [wt]
      | succ j =>
        have hpure : (PMF.pure (some i)) (some (i + (j + 1))) = 0 := by
          rw [PMF.pure_apply, ite_eq_right_of_eq_false _ _ (eq_false (by simp))]
        rw [hpure, mul_zero, add_zero,
          show i + (j + 1) = (i + 1) + j by ring, selPMF_some ws (i + 1) (R - w) hv.sub j,
          ← ENNReal.ofReal_mul (by
            have : w / R ≤ 1 := hwR
            linarith)]
        simp only [wt, List.getD_cons_succ]
        by_cases hRw : R - w = 0
        · have hzero : ws.getD j 0 = 0 := by
            have hle : ws.sum ≤ 0 := by linarith
            have hall : ∀ x ∈ ws, x = 0 := by
              intro x hx
              have hx0 := hv.1 x (by simp [hx])
              have := List.single_le_sum (fun y hy => hv.1 y (by simp [hy])) x hx
              linarith
            rcases Nat.lt_or_ge j ws.length with hj | hj
            · rw [List.getD_eq_getElem _ _ hj]; exact hall _ (List.getElem_mem hj)
            · rw [List.getD_eq_default _ _ hj]
          rw [hzero]
          simp [hRw]
        · congr 1
          field_simp

/-- **Expected bits.** At most `2` per weight. -/
theorem EBits_selR : ∀ (ws : List ℝ) (i : ℕ) (R : ℝ), Valid ws R →
    EBits (selR i ws R) ≤ 2 * ws.length
  | [], i, R, _ => by simp [selR, EBits_pure]
  | w :: ws, i, R, hv => by
    by_cases hw : w ≤ 0
    · simp only [selR, hw, ↓reduceIte]
      refine (EBits_selR ws (i + 1) R (hv.tail hw)).trans ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      gcongr
      exact le_self_add
    · simp only [selR, hw, ↓reduceIte]
      have hw0 : 0 < w := lt_of_not_ge hw
      have hsum := hv.2
      have hrs : 0 ≤ ws.sum := List.sum_nonneg fun x hx => hv.1 x (by simp [hx])
      simp only [List.sum_cons] at hsum
      have hR : 0 < R := by linarith
      have hwR : w ≤ R := by linarith
      have hc := hasLaw_coinR hR hw0.le hwR
      have hdet : ∀ b : Bool, (if b then Reader.pure (some i) else selR (i + 1) ws (R - w)).Det := by
        intro b; cases b
        · exact (hasLaw_selR ws (i + 1) (R - w) hv.sub).1
        · exact det_pure _
      rw [EBits_bind hc hdet, EBits_coinR hR hw0.le hwR]
      have hb : ∀ b : Bool, EBits (if b then Reader.pure (some i) else selR (i + 1) ws (R - w)) ≤
          2 * ws.length := by
        intro b; cases b
        · exact EBits_selR ws (i + 1) (R - w) hv.sub
        · simp [EBits_pure]
      have hle : ∑' b, (bern (ENNReal.ofReal (w / R))) b *
          EBits (if b then Reader.pure (some i) else selR (i + 1) ws (R - w)) ≤ 2 * ws.length := by
        calc ∑' b, (bern (ENNReal.ofReal (w / R))) b *
              EBits (if b then Reader.pure (some i) else selR (i + 1) ws (R - w))
            ≤ ∑' b, (bern (ENNReal.ofReal (w / R))) b * (2 * ws.length) :=
              ENNReal.tsum_le_tsum fun b => by gcongr; exact hb b
          _ = 2 * ws.length := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      calc 2 + ∑' b, (bern (ENNReal.ofReal (w / R))) b *
              EBits (if b then Reader.pure (some i) else selR (i + 1) ws (R - w))
          ≤ 2 + 2 * ws.length := by gcongr
        _ = 2 * (w :: ws).length := by simp; ring

/-! ### The certificate choice law -/

section Cert

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
variable {G : Graph.Multigraph V E} {ord : V → ℕ}

open Classical in
/-- The pairs, listed. On an index type `Fin k` this is the identity order (`eqE_fin_val`), so a
machine program can write the pair table (`BaseProgram.Tab`); on any other type it is
`Fintype.equivFin`. -/
def eqE (E : Type) [Fintype E] : Fin (Fintype.card E) ≃ E :=
  if h : ∃ k : ℕ, E = Fin k then
    (finCongr ((Fintype.card_congr (Equiv.cast h.choose_spec)).trans (Fintype.card_fin _))).trans
      (Equiv.cast h.choose_spec.symm)
  else (Fintype.equivFin E).symm

lemma cast_finCongr_val {m k : ℕ} (hk : Fin m = Fin k) (p : Fintype.card (Fin m) = k)
    (j : Fin (Fintype.card (Fin m))) :
    (((finCongr p).trans (Equiv.cast hk.symm) j : Fin m) : ℕ) = j := by
  have hmk : m = k := by
    have := Fintype.card_congr (Equiv.cast hk); simpa using this
  subst hmk
  simp

/-- **On `Fin m` the pair order is the identity.** -/
lemma eqE_fin_val (m : ℕ) (j : Fin (Fintype.card (Fin m))) : ((eqE (Fin m) j : Fin m) : ℕ) = j := by
  have h : ∃ k : ℕ, Fin m = Fin k := ⟨m, rfl⟩
  unfold eqE
  rw [dite_eq_left h]
  exact cast_finCongr_val h.choose_spec _ j

/-- The weights `c_U(e_j)`. -/
def certWs (G : Graph.Multigraph V E) (ord : V → ℕ) (U : ℝ) : List ℝ :=
  List.ofFn fun j : Fin (Fintype.card E) => clipped G ord U (eqE E j)

/-- Read an index as a pair (or the dummy). -/
def toE (o : Option ℕ) : Option E :=
  o.bind fun j => if h : j < Fintype.card E then some (eqE E ⟨j, h⟩) else none

lemma wt_certWs (U : ℝ) (j : Fin (Fintype.card E)) :
    wt (certWs G ord U) j = clipped G ord U (eqE E j) := by
  simp [wt, certWs, List.getD_eq_getElem?_getD]

lemma valid_cert (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) {U : ℝ} (hU : 0 < U) :
    Valid (certWs G ord U) (((Fintype.card V : ℝ) - 1) * U) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [certWs, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact clipped_nonneg _ _
  · have := total_le (G := G) (ord := ord) hinj hloop hsimple hU.le
    simp only [certWs, List.sum_ofFn]
    calc ∑ j, clipped G ord U (eqE E j) = ∑ e, clipped G ord U e :=
          Equiv.sum_comp (eqE E) (fun e => clipped G ord U e)
      _ ≤ _ := this

/-- A law on `Option α` is determined by its values on `some`. -/
lemma pmf_option_ext {α : Type} {μ ν : PMF (Option α)} (h : ∀ a, μ (some a) = ν (some a)) :
    μ = ν := by
  ext o
  cases o with
  | some a => exact h a
  | none =>
    have hμ := μ.tsum_coe
    have hν := ν.tsum_coe
    rw [tsum_option] at hμ hν
    have hs : ∑' a, μ (some a) = ∑' a, ν (some a) := tsum_congr h
    have hfin : ∑' a, ν (some a) ≠ ⊤ := by
      intro ht; rw [ht, add_top] at hν; exact ENNReal.one_ne_top hν.symm
    rw [hs] at hμ
    exact (ENNReal.add_left_inj hfin).1 (hμ.trans hν.symm)

/-- **The selection, read as a pair, has exactly the certificate law.** -/
theorem selPMF_cert (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) (hV : 1 < Fintype.card V) {U : ℝ} (hU : 0 < U) :
    (selPMF 0 (certWs G ord U) (((Fintype.card V : ℝ) - 1) * U)).map toE =
      certPMF hinj hloop hsimple hV hU := by
  have hv := valid_cert (G := G) (ord := ord) hinj hloop hsimple hU
  apply pmf_option_ext
  intro e
  rw [PMF.map_apply]
  set j := (eqE E).symm e
  rw [tsum_eq_single (some (j : ℕ))]
  · have hc : some e = toE (some (j : ℕ)) := by simp [toE, j.2, j]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have h0 := selPMF_some (certWs G ord U) 0 (((Fintype.card V : ℝ) - 1) * U) hv j
    rw [zero_add] at h0
    rw [h0, wt_certWs]
    simp only [certPMF, PMF.ofFintype_apply, j, Equiv.apply_symm_apply]
  · intro o ho
    rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    intro hc
    apply ho
    cases o with
    | none => simp [toE] at hc
    | some k =>
      simp only [toE, Option.bind_some] at hc
      split_ifs at hc with hk
      · simp only [Option.some.injEq] at hc
        have : (eqE E).symm e = ⟨k, hk⟩ := by rw [hc]; simp
        simp [j, this]

/-- The certificate reader. -/
def certR (G : Graph.Multigraph V E) (ord : V → ℕ) (U : ℝ) : Reader (Option E) :=
  Reader.map toE (selR 0 (certWs G ord U) (((Fintype.card V : ℝ) - 1) * U))

/-- **The certificate reader has the law `certPMF`.** -/
theorem hasLaw_certR (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) (hV : 1 < Fintype.card V) {U : ℝ} (hU : 0 < U) :
    (certR G ord U).HasLaw (certPMF hinj hloop hsimple hV hU) :=
  (hasLaw_map toE (hasLaw_selR _ 0 _ (valid_cert hinj hloop hsimple hU))).congr
    (selPMF_cert hinj hloop hsimple hV hU)

lemma length_certWs (U : ℝ) : (certWs G ord U).length = Fintype.card E := by simp [certWs]

theorem EBits_certR (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) {U : ℝ} (hU : 0 < U) :
    EBits (certR G ord U) ≤ 2 * Fintype.card E := by
  have hv := valid_cert (G := G) (ord := ord) hinj hloop hsimple hU
  rw [certR, EBits_map toE (hasLaw_selR _ 0 _ hv)]
  simpa [length_certWs] using EBits_selR _ 0 _ hv

end Cert

/-! ### Independent repetitions and the process -/

section Iid

variable {α : Type}

/-- `t` independent runs of `r`. -/
def iidR (r : Reader α) : ℕ → Reader (List α)
  | 0 => Reader.pure []
  | t + 1 => Reader.bind r fun a => Reader.map (a :: ·) (iidR r t)

/-- Their law. -/
def iidPMF (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | t + 1 => μ.bind fun a => (iidPMF μ t).map (a :: ·)

theorem hasLaw_iidR [Countable α] {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ) :
    ∀ t, (iidR r t).HasLaw (iidPMF μ t)
  | 0 => hasLaw_pure _
  | t + 1 => hasLaw_bind hr fun _ => hasLaw_map _ (hasLaw_iidR hr t)

theorem EBits_iidR [Countable α] {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ) {B : ℝ≥0∞}
    (hB : EBits r ≤ B) : ∀ t, EBits (iidR r t) ≤ t * B
  | 0 => by simp [iidR, EBits_pure]
  | t + 1 => by
    have hdet : ∀ a, (Reader.map (a :: ·) (iidR r t)).Det :=
      fun a => (hasLaw_map _ (hasLaw_iidR hr t)).1
    rw [iidR, EBits_bind hr hdet]
    have hrest : ∀ a, EBits (Reader.map (a :: ·) (iidR r t)) ≤ t * B := fun a => by
      rw [EBits_map _ (hasLaw_iidR hr t)]; exact EBits_iidR hr hB t
    have hsum : ∑' a, μ a * EBits (Reader.map (a :: ·) (iidR r t)) ≤ t * B :=
      calc ∑' a, μ a * EBits (Reader.map (a :: ·) (iidR r t)) ≤ ∑' a, μ a * (t * B) :=
            ENNReal.tsum_le_tsum fun a => by gcongr; exact hrest a
        _ = t * B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc EBits r + ∑' a, μ a * EBits (Reader.map (a :: ·) (iidR r t)) ≤ B + t * B :=
          add_le_add hB hsum
      _ = ((t + 1 : ℕ) : ℝ≥0∞) * B := by push_cast; ring

end Iid

section Process

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
variable (G : Graph.Multigraph V E) (L : ℕ)

/-- The law after `t` choices from a given state. -/
def lawFrom (q : PMF (Option E)) (st : PState E) : ℕ → PMF (PState E)
  | 0 => PMF.pure st
  | t + 1 => (lawFrom q st t).bind (nextLaw G L q)

lemma lawFrom_empty (q : PMF (Option E)) : ∀ t, lawFrom G L q PState.empty t = lawAt G L q t
  | 0 => rfl
  | t + 1 => by simp only [lawFrom, lawAt, lawFrom_empty q t]

/-- First-step decomposition. -/
lemma lawFrom_succ' (q : PMF (Option E)) : ∀ (t : ℕ) (st : PState E),
    lawFrom G L q st (t + 1) = q.bind fun o => lawFrom G L q (choose G L st o) t
  | 0, st => by
    simp only [lawFrom, PMF.pure_bind, nextLaw]
    rw [← PMF.bind_pure_comp]; rfl
  | t + 1, st => by
    rw [lawFrom, lawFrom_succ' q t st, PMF.bind_bind]
    rfl

/-- Folding the choices into the state. -/
def runChoices (st : PState E) (l : List (Option E)) : PState E := l.foldl (choose G L) st

theorem iid_map_run (q : PMF (Option E)) : ∀ (t : ℕ) (st : PState E),
    (iidPMF q t).map (runChoices G L st) = lawFrom G L q st t
  | 0, st => by simp [iidPMF, runChoices, lawFrom, PMF.pure_map]
  | t + 1, st => by
    rw [lawFrom_succ', iidPMF, PMF.map_bind]
    congr 1; funext o
    rw [PMF.map_comp, ← iid_map_run q t (choose G L st o)]
    rfl

/-- **The process from fair bits.** `t` independent certificate choices, inserted in order. -/
def procR (ord : V → ℕ) (U : ℝ) (t : ℕ) : Reader (PState E) :=
  Reader.map (runChoices G L PState.empty) (iidR (certR G ord U) t)

variable {G} {ord : V → ℕ}

/-- **The process reader has exactly the law `lawAt G L (certPMF …) t`** of §6.3. -/
theorem hasLaw_procR (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) (hV : 1 < Fintype.card V) {U : ℝ} (hU : 0 < U) (t : ℕ) :
    (procR G L ord U t).HasLaw (lawAt G L (certPMF hinj hloop hsimple hV hU) t) := by
  have h := hasLaw_map (runChoices G L PState.empty)
    (hasLaw_iidR (hasLaw_certR hinj hloop hsimple hV hU) t)
  refine h.congr ?_
  rw [iid_map_run, lawFrom_empty]

/-- **Expected fair bits of the process**: at most `2 m t`. -/
theorem EBits_iid_cert (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) (hV : 1 < Fintype.card V) {U : ℝ} (hU : 0 < U) (t : ℕ) :
    EBits (iidR (certR G ord U) t) ≤ t * (2 * Fintype.card E) :=
  EBits_iidR (hasLaw_certR hinj hloop hsimple hV hU) (EBits_certR hinj hloop hsimple hU) t

end Process

/-! ### Machine level: the sequential selection -/

section Machine

variable {w : ℕ} {p : Program}

lemma run_nop {st : State} {ω : ℕ → Bool} : Run w p .nop st ω st 1 := ⟨1, by simp [exec]⟩

/-- Record the selected index `j + 1` and stop. -/
def recBr : Stmt := .seq (.assign 25 (.bin .add (.reg 20) (.const 1))) (.assign 26 (.const 1))

/-- Flip the coin `w_j / R` (real registers `6`, `5`); on failure `R := R − w_j`. -/
def coinBr : Stmt :=
  .seq (.rassign 0 (.reg 6)) (.seq (.rassign 1 (.reg 5)) (.seq coinProg
    (.cond (.reg 0) recBr (.rassign 5 (.sub (.reg 5) (.reg 6))))))

/-- Skip a zero weight, else flip. -/
def testSt : Stmt := .cond (.rle (.reg 6) .zero) .nop coinBr

/-- Load `w_j` from real memory `WS + j`. -/
def loadW : Stmt := .rassign 6 (.load (.bin .add (.reg 22) (.reg 20)))

/-- `j := j + 1`. -/
def incJ : Stmt := .assign 20 (.bin .add (.reg 20) (.const 1))

/-- One index of the selection. -/
def selBody : Stmt := .seq loadW (.seq testSt incJ)

/-- Continue while `j < m` and nothing is selected. -/
def selGuard : Expr := .bin .mul (.bin .lt (.reg 20) (.reg 21)) (.bin .eq (.reg 26) (.const 0))

/-- The selection loop. -/
def selLoop : Stmt := .loop selGuard selBody

/-- **The selection program.** `m` in word register `21`, the weights at real memory
`WS, …, WS + m − 1` (`WS` in register `22`), the mass `R` in real register `5`; the result in
register `25` (`0` for the dummy, `j + 1` for index `j`). -/
def selProg : Stmt :=
  .seq (.assign 20 (.const 0)) (.seq (.assign 25 (.const 0)) (.seq (.assign 26 (.const 0)) selLoop))

/-- The output of the selection. -/
def outSel (st : State) : Option ℕ := if st.regs 25 = 0 then none else some (st.regs 25 - 1)

/-- The loop invariant, with the weights `ws` still to scan from index `i`. -/
structure SelInv (m WS : ℕ) (ws : List ℝ) (i : ℕ) (R : ℝ) (st : State) : Prop where
  r20 : st.regs 20 = i
  r21 : st.regs 21 = m
  r22 : st.regs 22 = WS
  r25 : st.regs 25 = 0
  r26 : st.regs 26 = 0
  r5 : st.rregs 5 = R
  len : i + ws.length = m
  ws : ∀ k < ws.length, st.rmem (WS + (i + k)) = ws.getD k 0

/-- **The selection loop refines `selR`.** -/
theorem sel_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {m WS : ℕ} (hm : WS + m + 1 < 2 ^ w) :
    ∀ (ws : List ℝ) (i : ℕ) (R : ℝ) (st : State) (o : Option ℕ) (n : ℕ),
      SelInv m WS ws i R st → Valid ws R → selR i ws R (shift st.pos ω) = some (o, n) →
      ∃ st' c, Run w p selLoop st ω st' c ∧ outSel st' = o ∧ st'.pos = st.pos + n ∧
        c ≤ 33 * n + 60 * (ws.length + 1)
  | [], i, R, st, o, n, hI, _, h => by
    simp only [selR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := pow_pos_one hw
    have him : i = m := by simpa using hI.len
    have hg : selGuard.eval w st = some 0 := by
      simp [selGuard, Expr.eval, BinOp.eval, hI.r20, hI.r21, hI.r26, him, h1]
    refine ⟨st, _, Run.loop_exit hg, by simp [outSel, hI.r25], by simp, ?_⟩
    simp [selGuard, Expr.size]
  | x :: ws, i, R, st, o, n, hI, hv, h => by
    have h1 := pow_pos_one hw
    have hlen := hI.len
    simp only [List.length_cons] at hlen
    have him : i < m := by omega
    have hWi : WS + i < 2 ^ w := by omega
    have hi1 : i + 1 < 2 ^ w := by omega
    have hx : st.rmem (WS + i) = x := by simpa using hI.ws 0 (by simp)
    have hg : selGuard.eval w st = some 1 := by
      simp [selGuard, Expr.eval, BinOp.eval, hI.r20, hI.r21, hI.r26, him, h1]
    set s1 : State := { st with rregs := Function.update st.rregs 6 x } with hs1
    have r1 : Run w p loadW st ω s1 5 := by
      have := Run.rassign (w := w) (p := p) (r := 6) (ω := ω) (st := st)
        (e := .load (.bin .add (.reg 22) (.reg 20))) (v := x)
        (by simp [RExpr.eval, Expr.eval, BinOp.eval, hI.r20, hI.r22, hWi, hx])
      simpa [loadW, RExpr.size, Expr.size] using this
    by_cases hxw : x ≤ 0
    · rw [show selR i (x :: ws) R = selR (i + 1) ws R by simp [selR, hxw]] at h
      have rc : Run w p testSt s1 ω s1 (3 + 1 + 1) := by
        have := Run.cond (w := w) (p := p) (e := .rle (.reg 6) .zero) (s := .nop) (t := coinBr)
          (st := s1) (st' := s1) (ω := ω) (v := 1) (c := 1)
          (by simp [Expr.eval, RExpr.eval, s1, hxw, show 0 < w by omega])
          (by simpa using (run_nop (w := w) (p := p) (st := s1) (ω := ω)))
        simpa [testSt, Expr.size, RExpr.size] using this
      set s3 : State := { s1 with regs := Function.update s1.regs 20 (i + 1) } with hs3
      have r3 : Run w p incJ s1 ω s3 4 := by
        have := Run.assign (w := w) (p := p) (r := 20) (ω := ω) (st := s1)
          (e := .bin .add (.reg 20) (.const 1)) (v := i + 1)
          (by simp [Expr.eval, BinOp.eval, s1, hI.r20, h1, hi1])
        simpa [incJ, Expr.size] using this
      have hI3 : SelInv m WS ws (i + 1) R s3 := by
        refine ⟨by simp [s3], ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
        · simp [s3, s1, hI.r21]
        · simp [s3, s1, hI.r22]
        · simp [s3, s1, hI.r25]
        · simp [s3, s1, hI.r26]
        · simp [s3, s1, hI.r5]
        · intro k hk
          have := hI.ws (k + 1) (by simp; omega)
          simp only [s3, s1]
          rw [show WS + (i + 1 + k) = WS + (i + (k + 1)) by ring, this]
          simp
      obtain ⟨st', c', hr', hout, hpos, hc'⟩ :=
        sel_loop hw hm ws (i + 1) R s3 o n hI3 (hv.tail hxw) (by simpa [s3, s1] using h)
      refine ⟨st', _, Run.loop_iter hg one_ne_zero (r1.seq (rc.seq r3)) hr', hout,
        by simpa [s3, s1] using hpos, ?_⟩
      simp only [selGuard, Expr.size, List.length_cons]
      omega
    · have hxpos : 0 < x := lt_of_not_ge hxw
      simp only [selR, hxw, ↓reduceIte] at h
      obtain ⟨b, n1, n2, hb, hgb, rfl⟩ := bind_eq_some.1 h
      set s2 : State := { s1 with rregs := Function.update s1.rregs 0 x } with hs2
      set s3 : State := { s2 with rregs := Function.update s2.rregs 1 R } with hs3
      have r2 : Run w p (.rassign 0 (.reg 6)) s1 ω s2 2 := by
        have := Run.rassign (w := w) (p := p) (r := 0) (ω := ω) (st := s1) (e := .reg 6) (v := x)
          (by simp [RExpr.eval, s1])
        simpa [RExpr.size] using this
      have r3 : Run w p (.rassign 1 (.reg 5)) s2 ω s3 2 := by
        have := Run.rassign (w := w) (p := p) (r := 1) (ω := ω) (st := s2) (e := .reg 5) (v := R)
          (by simp [RExpr.eval, s2, s1, hI.r5])
        simpa [RExpr.size] using this
      obtain ⟨s4, c4, r4, hbit, hpos4, hn1, hc4, hf4⟩ := coin_run (p := p) hw (x := x) (D := R)
        (st := s3) (by simp [s3, s2]) (by simp [s3]) (by simpa [s3, s2, s1] using hb)
      have h4r : ∀ r, 3 < r → s4.regs r = st.regs r := fun r hr => by
        rw [hf4.regs r (by omega)]
      have h4rr5 : s4.rregs 5 = R := by
        rw [hf4.rregs 5 (by norm_num)]; simp [s3, s2, s1, hI.r5]
      have h4rr6 : s4.rregs 6 = x := by
        rw [hf4.rregs 6 (by norm_num)]; simp [s3, s2, s1]
      have h4pos : s4.pos = st.pos + n1 := by rw [hpos4]
      cases b with
      | true =>
        simp only [↓reduceIte, Reader.pure, Option.some.injEq, Prod.mk.injEq] at hgb
        obtain ⟨rfl, rfl⟩ := hgb
        set s5 : State := { s4 with regs := Function.update s4.regs 25 (i + 1) } with hs5
        set s6 : State := { s5 with regs := Function.update s5.regs 26 1 } with hs6
        set s7 : State := { s6 with regs := Function.update s6.regs 20 (i + 1) } with hs7
        have r5 : Run w p recBr s4 ω s6 (4 + 2 + 1) := by
          have a1 := Run.assign (w := w) (p := p) (r := 25) (ω := ω) (st := s4)
            (e := .bin .add (.reg 20) (.const 1)) (v := i + 1)
            (by simp [Expr.eval, BinOp.eval, h4r 20 (by norm_num), hI.r20, h1, hi1])
          have a2 := Run.assign (w := w) (p := p) (r := 26) (ω := ω) (st := s5)
            (e := .const 1) (v := 1) (by simp [Expr.eval, h1])
          simpa [recBr, Expr.size] using a1.seq a2
        have rcd : Run w p (.cond (.reg 0) recBr (.rassign 5 (.sub (.reg 5) (.reg 6)))) s4 ω s6
            (1 + (4 + 2 + 1) + 1) :=
          Run.cond (v := 1) (by simp [Expr.eval, hbit, bitNat]) (by simpa using r5)
        have r7 : Run w p incJ s6 ω s7 4 := by
          have := Run.assign (w := w) (p := p) (r := 20) (ω := ω) (st := s6)
            (e := .bin .add (.reg 20) (.const 1)) (v := i + 1)
            (by simp [Expr.eval, BinOp.eval, s6, s5, h4r 20 (by norm_num), hI.r20, h1, hi1])
          simpa [incJ, Expr.size] using this
        have rbody : Run w p selBody st ω s7 _ :=
          r1.seq (((Run.cond (v := 0) (by simp [Expr.eval, RExpr.eval, s1, hxw,
              show 0 < w by omega])
            (by simpa [coinBr] using r2.seq (r3.seq (r4.seq rcd)))).cost_eq rfl).seq r7)
        have hg7 : selGuard.eval w s7 = some 0 := by
          by_cases hc : i + 1 < m <;>
            simp [selGuard, Expr.eval, BinOp.eval, s7, s6, s5, h1, h4r 21 (by norm_num), hI.r21, hc]
        refine ⟨s7, _, Run.loop_iter hg one_ne_zero rbody (Run.loop_exit hg7), ?_, ?_, ?_⟩
        · simp [outSel, s7, s6, s5]
        · simp [s7, s6, s5, h4pos]
        · simp only [selGuard, Expr.size, RExpr.size, List.length_cons]
          omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hgb
        set s5 : State := { s4 with rregs := Function.update s4.rregs 5 (R - x) } with hs5
        set s6 : State := { s5 with regs := Function.update s5.regs 20 (i + 1) } with hs6
        have r5 : Run w p (.rassign 5 (.sub (.reg 5) (.reg 6))) s4 ω s5 4 := by
          have := Run.rassign (w := w) (p := p) (r := 5) (ω := ω) (st := s4)
            (e := .sub (.reg 5) (.reg 6)) (v := R - x) (by simp [RExpr.eval, h4rr5, h4rr6])
          simpa [RExpr.size] using this
        have rcd : Run w p (.cond (.reg 0) recBr (.rassign 5 (.sub (.reg 5) (.reg 6)))) s4 ω s5
            (1 + 4 + 1) :=
          Run.cond (v := 0) (by simp [Expr.eval, hbit, bitNat]) (by simpa using r5)
        have r6 : Run w p incJ s5 ω s6 4 := by
          have := Run.assign (w := w) (p := p) (r := 20) (ω := ω) (st := s5)
            (e := .bin .add (.reg 20) (.const 1)) (v := i + 1)
            (by simp [Expr.eval, BinOp.eval, s5, h4r 20 (by norm_num), hI.r20, h1, hi1])
          simpa [incJ, Expr.size] using this
        have rbody : Run w p selBody st ω s6 _ :=
          r1.seq (((Run.cond (v := 0) (by simp [Expr.eval, RExpr.eval, s1, hxw,
              show 0 < w by omega])
            (by simpa [coinBr] using r2.seq (r3.seq (r4.seq rcd)))).cost_eq rfl).seq r6)
        have hI6 : SelInv m WS ws (i + 1) (R - x) s6 := by
          refine ⟨by simp [s6], ?_, ?_, ?_, ?_, by simp [s6, s5], by omega, ?_⟩
          · simp [s6, s5, h4r 21 (by norm_num), hI.r21]
          · simp [s6, s5, h4r 22 (by norm_num), hI.r22]
          · simp [s6, s5, h4r 25 (by norm_num), hI.r25]
          · simp [s6, s5, h4r 26 (by norm_num), hI.r26]
          · intro k hk
            have := hI.ws (k + 1) (by simp; omega)
            simp only [s6, s5]
            rw [hf4.rmem, show WS + (i + 1 + k) = WS + (i + (k + 1)) by ring]
            simpa [s3, s2, s1] using this
        obtain ⟨st', c', hr', hout, hpos, hc'⟩ := sel_loop hw hm ws (i + 1) (R - x) s6 o n2 hI6
          hv.sub (by rw [show s6.pos = st.pos + n1 by simp [s6, s5, h4pos], ← shift_shift]
                     exact hgb)
        refine ⟨st', _, Run.loop_iter hg one_ne_zero rbody hr', hout, ?_, ?_⟩
        · rw [hpos]; simp [s6, s5, h4pos]; ring
        · simp only [selGuard, Expr.size, RExpr.size, List.length_cons]
          omega

/-- The input of the selection program. -/
structure SelIn (m WS : ℕ) (ws : List ℝ) (R : ℝ) (st : State) : Prop where
  r21 : st.regs 21 = m
  r22 : st.regs 22 = WS
  r5 : st.rregs 5 = R
  len : ws.length = m
  ws : ∀ k < m, st.rmem (WS + k) = ws.getD k 0

/-- Registers the selection program may write. -/
def selW (r : ℕ) : Prop := r ≤ 3 ∨ r = 20 ∨ r = 25 ∨ r = 26

/-- Real registers the selection program may write. -/
def selRW (r : ℕ) : Prop := r ≤ 1 ∨ r = 5 ∨ r = 6

lemma ok_selProg : OK selW selRW selProg := by
  simp [OK, selW, selRW, selProg, selLoop, selBody, loadW, testSt, coinBr, recBr, incJ, coinProg,
    ratioLoop, ratioBody]

/-- **The selection program refines `selR 0 ws R`**, with its exact bit count, cost
`≤ 33 n + 60 m + 80`, and frame. -/
theorem selProg_run (hw : 1 ≤ w) {m WS : ℕ} (hm : WS + m + 1 < 2 ^ w) {ws : List ℝ} {R : ℝ}
    (hv : Valid ws R) {st : State} (hin : SelIn m WS ws R st) {ω : ℕ → Bool} {o : Option ℕ}
    {n : ℕ} (h : selR 0 ws R (shift st.pos ω) = some (o, n)) :
    ∃ st' c, Run w p selProg st ω st' c ∧ outSel st' = o ∧ st'.pos = st.pos + n ∧
      c ≤ 33 * n + (60 * m + 80) ∧ Fr selW selRW st st' := by
  have h1 := pow_pos_one hw
  set s1 : State := { st with regs := Function.update st.regs 20 0 } with hs1
  set s2 : State := { s1 with regs := Function.update s1.regs 25 0 } with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 26 0 } with hs3
  have r1 : Run w p (.assign 20 (.const 0)) st ω s1 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 20) (ω := ω) (st := st)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have r2 : Run w p (.assign 25 (.const 0)) s1 ω s2 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 25) (ω := ω) (st := s1)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have r3 : Run w p (.assign 26 (.const 0)) s2 ω s3 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 26) (ω := ω) (st := s2)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have hI : SelInv m WS ws 0 R s3 := by
    refine ⟨by simp [s3, s2, s1], by simp [s3, s2, s1, hin.r21], by simp [s3, s2, s1, hin.r22],
      by simp [s3, s2], by simp [s3], by simp [s3, s2, s1, hin.r5], by simp [hin.len], ?_⟩
    intro k hk
    simpa [s3, s2, s1] using hin.ws k (by rw [← hin.len]; exact hk)
  obtain ⟨st', c, hr, hout, hpos, hc⟩ :=
    sel_loop (p := p) hw hm ws 0 R s3 o n hI hv (by simpa [s3, s2, s1] using h)
  have hrun := r1.seq (r2.seq (r3.seq hr))
  refine ⟨st', _, hrun, hout, by simpa [s3, s2, s1] using hpos, ?_, hrun.frame ok_selProg⟩
  rw [hin.len] at hc
  omega

/-- **The selection program refines `selR 0 ws R`** (for every number of bits read), at cost
`≤ 33 n + 60 m + 80`. -/
theorem selProg_refines (hw : 1 ≤ w) {m WS : ℕ} (hm : WS + m + 1 < 2 ^ w) {ws : List ℝ} {R : ℝ}
    (hv : Valid ws R) {st : State} (hin : SelIn m WS ws R st) (N : ℕ) :
    Refines w p selProg st (selR 0 ws R) outSel N 33 (60 * m + 80) := by
  intro ω o n h _
  obtain ⟨st', c, hr, hout, -, hc, -⟩ := selProg_run (p := p) hw hm hv hin h
  exact ⟨st', c, hr, hout, hc⟩

/-- The weights `WS, …` of the input, as a list. -/
lemma valid_le_length {ws : List ℝ} {R : ℝ} (hv : Valid ws R) :
    EBits (selR 0 ws R) ≤ 2 * ws.length := EBits_selR ws 0 R hv

/-- **Law of the selection program.** For every output `o` and every `N ≥ 1`, the probability that
the program halts with output `o` is within `2m/N` of `selPMF 0 ws R o`. -/
theorem selProg_law (hw : 1 ≤ w) {m WS : ℕ} (hm : WS + m + 1 < 2 ^ w) {ws : List ℝ} {R : ℝ}
    (hv : Valid ws R) {st : State} (hin : SelIn m WS ws R st) {N : ℕ} (hN : N ≠ 0)
    (o : Option ℕ) :
    selPMF 0 ws R o ≤ coins (ProgOut w p selProg st outSel o) + 2 * m / N ∧
      coins (ProgOut w p selProg st outSel o) ≤ selPMF 0 ws R o + 2 * m / N := by
  have hl := hasLaw_selR ws 0 R hv
  have hR := selProg_refines (p := p) hw hm hv hin N
  obtain ⟨a1, a2⟩ := refines_law hl hR o
  have hb : coins (Bad (selR 0 ws R) st.pos N) ≤ 2 * m / N := by
    refine (bad_le hl.1 st.pos hN).trans ?_
    have hE := EBits_selR ws 0 R hv
    rw [hin.len] at hE
    gcongr
  exact ⟨a1.trans (by gcongr), a2.trans (by gcongr)⟩

/-- Letting the bit budget go to infinity. -/
lemma le_of_forall_div {x y E : ℝ≥0∞} (hE : E ≠ ⊤) (h : ∀ N : ℕ, N ≠ 0 → x ≤ y + E / N) :
    x ≤ y := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (E / ε).toReal
  have hN0 : N ≠ 0 := by
    rintro rfl; simp only [Nat.cast_zero] at hN; exact absurd hN (not_lt.2 ENNReal.toReal_nonneg)
  refine (h N hN0).trans ?_
  gcongr
  have hfin : E / ε ≠ ⊤ := ENNReal.div_ne_top hE (by exact_mod_cast hε.ne')
  have hlt : E / ε < N := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_iff_lt_toReal ENNReal.toReal_nonneg (by simp)).2 (by simpa using hN)
  rw [ENNReal.div_le_iff (by exact_mod_cast hN0) (by simp)]
  rw [ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hε.ne')) (Or.inl (by simp))] at hlt
  rw [mul_comm (ε : ℝ≥0∞)]; exact hlt.le

/-- **Exact law transfer.** A program that refines a reader for every bit budget has exactly the
reader's law (the reader reads finitely many bits in expectation). -/
theorem law_exact {α : Type} [Countable α] {s : Stmt} {st : State} {r : Reader α}
    {out : State → α} {A B : ℕ} {μ : PMF α} (hr : r.HasLaw μ) {E : ℝ≥0∞} (hE : EBits r ≤ E)
    (hEf : E ≠ ⊤) (hR : ∀ N, Refines w p s st r out N A B) (a : α) :
    coins (ProgOut w p s st out a) = μ a := by
  have hb : ∀ N : ℕ, N ≠ 0 → coins (Bad r st.pos N) ≤ E / N := fun N hN =>
    (bad_le hr.1 st.pos hN).trans (by gcongr)
  refine le_antisymm (le_of_forall_div hEf fun N hN => ?_) (le_of_forall_div hEf fun N hN => ?_)
  · exact (refines_law hr (hR N) a).2.trans (by gcongr; exact hb N hN)
  · exact (refines_law hr (hR N) a).1.trans (by gcongr; exact hb N hN)

/-- **Exact law of the selection program**: the program halts with output `o` with probability
exactly `selPMF 0 ws R o`. -/
theorem selProg_law_exact (hw : 1 ≤ w) {m WS : ℕ} (hm : WS + m + 1 < 2 ^ w) {ws : List ℝ}
    {R : ℝ} (hv : Valid ws R) {st : State} (hin : SelIn m WS ws R st) (o : Option ℕ) :
    coins (ProgOut w p selProg st outSel o) = selPMF 0 ws R o :=
  law_exact (hasLaw_selR ws 0 R hv) (EBits_selR ws 0 R hv)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))
    (fun N => selProg_refines hw hm hv hin N) o

/-- Reading the output through a map. -/
lemma refines_map {α β : Type} {s : Stmt} {st : State} {r : Reader α} {out : State → α}
    {N A B : ℕ} (f : α → β) (hR : Refines w p s st r out N A B) :
    Refines w p s st (Reader.map f r) (f ∘ out) N A B := by
  intro ω b n h hn
  obtain ⟨a, ha, rfl⟩ := map_eq_some.1 h
  obtain ⟨st', c, hrun, hout, hc⟩ := hR ω a n ha hn
  exact ⟨st', c, hrun, by simp [hout], hc⟩

/-- A deterministic prefix that does not read bits. -/
lemma refines_seq_det {α : Type} {pre s : Stmt} {st st1 : State} {c0 : ℕ} {r : Reader α}
    {out : State → α} {N A B : ℕ} (hpre : ∀ ω, Run w p pre st ω st1 c0) (hpos : st1.pos = st.pos)
    (hR : Refines w p s st1 r out N A B) : Refines w p (.seq pre s) st r out N A (B + c0 + 1) := by
  intro ω a n h hn
  rw [← hpos] at h
  obtain ⟨st', c, hrun, hout, hc⟩ := hR ω a n h hn
  exact ⟨st', c0 + c + 1, (hpre ω).seq hrun, hout, by omega⟩

/-- **Expected cost of the selection program**: at most `66 m + 60 m + 80`, i.e. `O(m)`, on the
event that fewer than `N` bits are read (for every `N`). -/
theorem selProg_cost (hw : 1 ≤ w) {m WS : ℕ} (hm : WS + m + 1 < 2 ^ w) {ws : List ℝ} {R : ℝ}
    (hv : Valid ws R) {st : State} (hin : SelIn m WS ws R st) (N : ℕ) :
    ∫⁻ ω, (Bad (selR 0 ws R) st.pos N)ᶜ.indicator (haltCost w p selProg st) ω ∂coins ≤
      33 * (2 * m) + (60 * m + 80 : ℕ) := by
  refine (refines_cost (hasLaw_selR ws 0 R hv).1 (selProg_refines (p := p) hw hm hv hin N)).trans ?_
  have hE := EBits_selR ws 0 R hv
  rw [hin.len] at hE
  push_cast
  gcongr

/-! ### Machine level: the certificate weights and the mass `(n−1)U` -/

lemma run_rstore {a : Expr} {e : RExpr} {st : State} {ω : ℕ → Bool} {x : ℕ} {v : ℝ}
    (ha : a.eval w st = some x) (he : e.eval w st = some v) :
    Run w p (.rstore a e) st ω
      { st with rmem := Function.update st.rmem x v, touched := st.touch x }
      (a.size + e.size + 1) :=
  ⟨1, by simp [exec, ha, he]⟩

/-- The clipped capacity `max 0 (min U (L + C) − L)`, in the form the program computes it. -/
def cv (U L C : ℝ) : ℝ :=
  if (if U ≤ L + C then U else L + C) - L ≤ 0 then 0 else (if U ≤ L + C then U else L + C) - L

lemma cv_eq (U L C : ℝ) : cv U L C = max 0 (min U (L + C) - L) := by
  unfold cv
  have hm : (if U ≤ L + C then U else L + C) = min U (L + C) := by
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  rw [hm]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

/-- One pair: `lo, c` from real memory `LO + j, CP + j` (registers `32, 33`), threshold `U` in real
register `10`; store `c_U` at `CU + j` (register `34`). -/
def clipBody : Stmt :=
  .seq (.rassign 11 (.load (.bin .add (.reg 32) (.reg 30))))
  (.seq (.rassign 12 (.add (.reg 11) (.load (.bin .add (.reg 33) (.reg 30)))))
  (.seq (.cond (.rle (.reg 10) (.reg 12)) (.rassign 13 (.reg 10)) (.rassign 13 (.reg 12)))
  (.seq (.rassign 14 (.sub (.reg 13) (.reg 11)))
  (.seq (.cond (.rle (.reg 14) .zero) (.rstore (.bin .add (.reg 34) (.reg 30)) .zero)
      (.rstore (.bin .add (.reg 34) (.reg 30)) (.reg 14)))
  (.assign 30 (.bin .add (.reg 30) (.const 1)))))))

/-- The loop over the pairs (`m` in register `31`). -/
def clipLoop : Stmt := .loop (.bin .lt (.reg 30) (.reg 31)) clipBody

/-- **The clipped capacities.** -/
def clipProg : Stmt := .seq (.assign 30 (.const 0)) clipLoop

/-- Input of `clipProg`. -/
structure ClipIn (m LO CP CU : ℕ) (U : ℝ) (lo cap : ℕ → ℝ) (st : State) : Prop where
  r31 : st.regs 31 = m
  r32 : st.regs 32 = LO
  r33 : st.regs 33 = CP
  r34 : st.regs 34 = CU
  rr10 : st.rregs 10 = U
  los : ∀ k < m, st.rmem (LO + k) = lo k
  caps : ∀ k < m, st.rmem (CP + k) = cap k

theorem clip_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {m LO CP CU : ℕ} {U : ℝ} {lo cap : ℕ → ℝ}
    (hb : CU + m < 2 ^ w) (hLO : LO + m ≤ CU) (hCP : CP + m ≤ CU) :
    ∀ (r : ℕ) (st : State), ClipIn m LO CP CU U lo cap st → st.regs 30 + r = m →
      ∃ st' c, Run w p clipLoop st ω st' c ∧ ClipIn m LO CP CU U lo cap st' ∧
        (∀ k, st.regs 30 ≤ k → k < m → st'.rmem (CU + k) = cv U (lo k) (cap k)) ∧
        (∀ a, a < CU + st.regs 30 → st'.rmem a = st.rmem a) ∧ st'.pos = st.pos ∧
        st'.mem = st.mem ∧ (∀ r', r' ≠ 30 → st'.regs r' = st.regs r') ∧
        (∀ r', (r' < 11 ∨ 14 < r') → st'.rregs r' = st.rregs r') ∧ st'.regs 30 = m ∧
        c ≤ 60 * r + 5
  | 0, st, hI, hr => by
    have h1 := pow_pos_one hw
    have hg : (Expr.bin .lt (.reg 30) (.reg 31)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, hI.r31, show st.regs 30 = m by omega]
    refine ⟨st, _, Run.loop_exit hg, hI, fun k hk hkm => by omega, fun _ _ => rfl, rfl, rfl,
      fun _ _ => rfl, fun _ _ => rfl, by omega, by simp [Expr.size]⟩
  | r + 1, st, hI, hr => by
    have h1 := pow_pos_one hw
    have hw0 : 0 < w := by omega
    set j := st.regs 30 with hj
    have hjm : j < m := by omega
    have hLj : LO + j < 2 ^ w := by omega
    have hCj : CP + j < 2 ^ w := by omega
    have hUj : CU + j < 2 ^ w := by omega
    have hj1 : j + 1 < 2 ^ w := by omega
    set L := lo j
    set C := cap j
    set M := if U ≤ L + C then U else L + C
    have hg : (Expr.bin .lt (.reg 30) (.reg 31)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, hI.r31, ← hj, hjm, h1]
    set t1 : State := { st with rregs := Function.update st.rregs 11 L } with ht1
    set t2 : State := { t1 with rregs := Function.update t1.rregs 12 (L + C) } with ht2
    set t3 : State := { t2 with rregs := Function.update t2.rregs 13 M } with ht3
    set t4 : State := { t3 with rregs := Function.update t3.rregs 14 (M - L) } with ht4
    set t5 : State := { t4 with rmem := Function.update t4.rmem (CU + j) (cv U L C)
                                touched := t4.touch (CU + j) } with ht5
    set t6 : State := { t5 with regs := Function.update t5.regs 30 (j + 1) } with ht6
    have q1 : Run w p (.rassign 11 (.load (.bin .add (.reg 32) (.reg 30)))) st ω t1 5 := by
      simpa [RExpr.size, Expr.size] using Run.rassign (w := w) (p := p) (r := 11) (ω := ω)
        (st := st) (e := .load (.bin .add (.reg 32) (.reg 30))) (v := L)
        (by simp [RExpr.eval, Expr.eval, BinOp.eval, hI.r32, ← hj, hLj, hI.los j hjm, L])
    have q2 : Run w p (.rassign 12 (.add (.reg 11) (.load (.bin .add (.reg 33) (.reg 30)))))
        t1 ω t2 7 := by
      simpa [RExpr.size, Expr.size] using Run.rassign (w := w) (p := p) (r := 12) (ω := ω)
        (st := t1) (e := .add (.reg 11) (.load (.bin .add (.reg 33) (.reg 30)))) (v := L + C)
        (by simp [RExpr.eval, Expr.eval, BinOp.eval, t1, hI.r33, ← hj, hCj, hI.caps j hjm, C])
    have q3 : Run w p (.cond (.rle (.reg 10) (.reg 12)) (.rassign 13 (.reg 10))
        (.rassign 13 (.reg 12))) t2 ω t3 6 := by
      by_cases hU : U ≤ L + C
      · have a := Run.rassign (w := w) (p := p) (r := 13) (ω := ω) (st := t2) (e := .reg 10)
          (v := U) (by simp [RExpr.eval, t2, t1, hI.rr10])
        rw [show ({ t2 with rregs := Function.update t2.rregs 13 U } : State) = t3 by
          simp [t3, M, hU]] at a
        refine (Run.cond (w := w) (p := p) (v := 1)
          (st := t2) (ω := ω)
          (e := .rle (.reg 10) (.reg 12)) (s := .rassign 13 (.reg 10)) (t := .rassign 13 (.reg 12))
          (by simp [Expr.eval, RExpr.eval, t2, t1, hI.rr10, hU, hw0])
          (by simpa only [one_ne_zero, ↓reduceIte] using a)).cost_eq (by simp [Expr.size, RExpr.size])
      · have a := Run.rassign (w := w) (p := p) (r := 13) (ω := ω) (st := t2) (e := .reg 12)
          (v := L + C) (by simp [RExpr.eval, t2])
        rw [show ({ t2 with rregs := Function.update t2.rregs 13 (L + C) } : State) = t3 by
          simp [t3, M, hU]] at a
        refine (Run.cond (w := w) (p := p) (v := 0)
          (st := t2) (ω := ω)
          (e := .rle (.reg 10) (.reg 12)) (s := .rassign 13 (.reg 10)) (t := .rassign 13 (.reg 12))
          (by simp [Expr.eval, RExpr.eval, t2, t1, hI.rr10, hU, hw0])
          (by simpa only [↓reduceIte] using a)).cost_eq (by simp [Expr.size, RExpr.size])
    have q4 : Run w p (.rassign 14 (.sub (.reg 13) (.reg 11))) t3 ω t4 4 := by
      simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 14) (ω := ω) (st := t3)
        (e := .sub (.reg 13) (.reg 11)) (v := M - L) (by simp [RExpr.eval, t3, t2, t1])
    have q5 : Run w p (.cond (.rle (.reg 14) .zero) (.rstore (.bin .add (.reg 34) (.reg 30)) .zero)
        (.rstore (.bin .add (.reg 34) (.reg 30)) (.reg 14))) t4 ω t5 9 := by
      have hadr : (Expr.bin .add (.reg 34) (.reg 30)).eval w t4 = some (CU + j) := by
        simp [Expr.eval, BinOp.eval, t4, t3, t2, t1, hI.r34, ← hj, hUj]
      by_cases hd : M - L ≤ 0
      · have a := run_rstore (w := w) (p := p) (ω := ω) (st := t4) (e := .zero) (v := 0) hadr
          (by simp [RExpr.eval])
        rw [show ({ t4 with rmem := Function.update t4.rmem (CU + j) 0
                            touched := t4.touch (CU + j) } : State) = t5 by simp [t5, cv, M, hd]] at a
        refine (Run.cond (w := w) (p := p) (v := 1)
          (st := t4) (ω := ω)
          (e := .rle (.reg 14) .zero) (s := .rstore (.bin .add (.reg 34) (.reg 30)) .zero)
          (t := .rstore (.bin .add (.reg 34) (.reg 30)) (.reg 14))
          (by simp [Expr.eval, RExpr.eval, t4, hd, hw0])
          (by simpa only [one_ne_zero, ↓reduceIte] using a)).cost_eq (by simp [Expr.size, RExpr.size])
      · have a := run_rstore (w := w) (p := p) (ω := ω) (st := t4) (e := .reg 14) (v := M - L)
          hadr (by simp [RExpr.eval, t4])
        rw [show ({ t4 with rmem := Function.update t4.rmem (CU + j) (M - L)
                            touched := t4.touch (CU + j) } : State) = t5 by simp [t5, cv, M, hd]] at a
        refine (Run.cond (w := w) (p := p) (v := 0)
          (st := t4) (ω := ω)
          (e := .rle (.reg 14) .zero) (s := .rstore (.bin .add (.reg 34) (.reg 30)) .zero)
          (t := .rstore (.bin .add (.reg 34) (.reg 30)) (.reg 14))
          (by simp [Expr.eval, RExpr.eval, t4, hd, hw0])
          (by simpa only [↓reduceIte] using a)).cost_eq (by simp [Expr.size, RExpr.size])
    have q6 : Run w p (.assign 30 (.bin .add (.reg 30) (.const 1))) t5 ω t6 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 30) (ω := ω) (st := t5)
        (e := .bin .add (.reg 30) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, t5, t4, t3, t2, t1, ← hj, h1, hj1])
    have rbody : Run w p clipBody st ω t6 _ :=
      q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q6))))
    have hrm : ∀ a, a ≠ CU + j → t6.rmem a = st.rmem a := fun a ha => by
      simp [t6, t5, t4, t3, t2, t1, Function.update_of_ne ha]
    have hI6 : ClipIn m LO CP CU U lo cap t6 := by
      refine ⟨by simp [t6, t5, t4, t3, t2, t1, hI.r31], by simp [t6, t5, t4, t3, t2, t1, hI.r32],
        by simp [t6, t5, t4, t3, t2, t1, hI.r33], by simp [t6, t5, t4, t3, t2, t1, hI.r34],
        by simp [t6, t5, t4, t3, t2, t1, hI.rr10], fun k hk => ?_, fun k hk => ?_⟩
      · rw [hrm _ (by omega)]; exact hI.los k hk
      · rw [hrm _ (by omega)]; exact hI.caps k hk
    obtain ⟨st', c', hr', hI', hv', hold', hpos', hmem', hregs', hrregs', h30', hc'⟩ :=
      clip_loop hw hb hLO hCP r t6 hI6 (by simp [t6]; omega)
    have h6_30 : t6.regs 30 = j + 1 := by simp [t6]
    refine ⟨st', _, Run.loop_iter hg one_ne_zero rbody hr', hI', fun k hk hkm => ?_,
      fun a ha => ?_, ?_, ?_, fun r' hr'' => ?_, fun r' hr'' => ?_, h30', ?_⟩
    · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · rw [hold' _ (by rw [h6_30]; omega)]; simp [t6, t5, L, C]
      · exact hv' k (by rw [h6_30]; omega) hkm
    · rw [hold' _ (by rw [h6_30]; omega), hrm _ (by omega)]
    · rw [hpos']
    · rw [hmem']
    · rw [hregs' r' hr'']; simp [t6, t5, t4, t3, t2, t1, Function.update_of_ne hr'']
    · rw [hrregs' r' hr'']
      have h11 : r' ≠ 11 := by omega
      have h12 : r' ≠ 12 := by omega
      have h13 : r' ≠ 13 := by omega
      have h14 : r' ≠ 14 := by omega
      simp [t6, t5, t4, t3, t2, t1, Function.update_of_ne h11, Function.update_of_ne h12,
        Function.update_of_ne h13, Function.update_of_ne h14]
    · simp only [Expr.size] at hc' ⊢
      omega

/-- `R := R + U` (real registers `15`, `10`); counter in register `35`. -/
def mulBody : Stmt :=
  .seq (.rassign 15 (.add (.reg 15) (.reg 10))) (.assign 35 (.bin .add (.reg 35) (.const 1)))

/-- Repeat `K` times (`K` in register `36`). -/
def mulLoop : Stmt := .loop (.bin .lt (.reg 35) (.reg 36)) mulBody

/-- **`K · U` by `K` additions** (the model has no real multiplication). -/
def mulProg : Stmt := .seq (.rassign 15 .zero) (.seq (.assign 35 (.const 0)) mulLoop)

theorem mul_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {K : ℕ} {U : ℝ} (hK : K < 2 ^ w) :
    ∀ (r : ℕ) (st : State), st.regs 36 = K → st.rregs 10 = U → st.regs 35 + r = K →
      st.rregs 15 = (st.regs 35 : ℝ) * U →
      ∃ st' c, Run w p mulLoop st ω st' c ∧ st'.rregs 15 = K * U ∧ st'.pos = st.pos ∧
        st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ (∀ r', r' ≠ 35 → st'.regs r' = st.regs r') ∧
        (∀ r', r' ≠ 15 → st'.rregs r' = st.rregs r') ∧ c ≤ 13 * r + 4
  | 0, st, h36, h10, hr, h15 => by
    have h1 := pow_pos_one hw
    have h35 : st.regs 35 = K := by omega
    have hg : (Expr.bin .lt (.reg 35) (.reg 36)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, h36, h35]
    refine ⟨st, _, Run.loop_exit hg, by rw [h15, h35], rfl, rfl, rfl, fun _ _ => rfl,
      fun _ _ => rfl, by simp [Expr.size]⟩
  | r + 1, st, h36, h10, hr, h15 => by
    have h1 := pow_pos_one hw
    set j := st.regs 35 with hj
    have hjK : j < K := by omega
    have hj1 : j + 1 < 2 ^ w := by omega
    have hg : (Expr.bin .lt (.reg 35) (.reg 36)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h36, ← hj, hjK, h1]
    set u1 : State := { st with rregs := Function.update st.rregs 15 ((j : ℝ) * U + U) } with hu1
    set u2 : State := { u1 with regs := Function.update u1.regs 35 (j + 1) } with hu2
    have q1 : Run w p (.rassign 15 (.add (.reg 15) (.reg 10))) st ω u1 4 := by
      simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 15) (ω := ω) (st := st)
        (e := .add (.reg 15) (.reg 10)) (v := (j : ℝ) * U + U) (by simp [RExpr.eval, h15, h10])
    have q2 : Run w p (.assign 35 (.bin .add (.reg 35) (.const 1))) u1 ω u2 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 35) (ω := ω) (st := u1)
        (e := .bin .add (.reg 35) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, u1, ← hj, h1, hj1])
    obtain ⟨st', c', hr', h15', hpos', hmem', hrmem', hregs', hrregs', hc'⟩ :=
      mul_loop (U := U) hw hK r u2 (by simp [u2, u1, h36]) (by simp [u2, u1, h10])
        (by simp [u2]; omega) (by simp [u2, u1]; ring)
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', h15', by rw [hpos'],
      by rw [hmem'], by rw [hrmem'], fun r' h => ?_, fun r' h => ?_, ?_⟩
    · rw [hregs' r' h]; simp [u2, u1, Function.update_of_ne h]
    · rw [hrregs' r' h]; simp [u2, u1, Function.update_of_ne h]
    · simp only [Expr.size] at hc' ⊢
      omega

/-- A prefix that does not read bits, followed by a refining program. -/
lemma refines_seq_pre {α : Type} {pre s : Stmt} {st : State} {r : Reader α} {out : State → α}
    {N A B C0 : ℕ} {P : State → Prop}
    (hpre : ∀ ω, ∃ st1 c0, Run w p pre st ω st1 c0 ∧ P st1 ∧ st1.pos = st.pos ∧ c0 ≤ C0)
    (hR : ∀ st1, P st1 → Refines w p s st1 r out N A B) :
    Refines w p (.seq pre s) st r out N A (B + C0 + 1) := by
  intro ω a n h hn
  obtain ⟨st1, c0, hrun, hP, hpos, hc0⟩ := hpre ω
  rw [← hpos] at h
  obtain ⟨st', c, hr2, hout, hc⟩ := hR st1 hP ω a n h hn
  exact ⟨st', c0 + c + 1, hrun.seq hr2, hout, by omega⟩

section CertProg

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
variable {G : Graph.Multigraph V E} {ord : V → ℕ}

/-- `lo_e` of the `k`-th pair (`0` past the end). -/
def loF (G : Graph.Multigraph V E) (ord : V → ℕ) (k : ℕ) : ℝ :=
  if h : k < Fintype.card E then lo G ord (eqE E ⟨k, h⟩) else 0

/-- `c_e` of the `k`-th pair (`0` past the end). -/
def capF (G : Graph.Multigraph V E) (k : ℕ) : ℝ :=
  if h : k < Fintype.card E then G.cap (eqE E ⟨k, h⟩) else 0

/-- Prepare the selection: clipped capacities, `(n−1)U`, and the selection's registers. -/
def certPre : Stmt :=
  .seq clipProg (.seq mulProg (.seq (.assign 21 (.reg 31)) (.seq (.assign 22 (.reg 34))
    (.rassign 5 (.reg 15)))))

/-- **The certificate sampler**: one choice of the §6.3 process. -/
def certProg : Stmt := .seq certPre selProg

/-- Input of the certificate sampler: the MA values `lo_e` and the capacities `c_e` of the pairs
(in the order `eqE`) at real memory `LO + k`, `CP + k`, the threshold `U` in real register `10`,
`m = |E|`, `LO, CP, CU` in registers `31–34`, and `n − 1` in register `36`. -/
structure CertIn (G : Graph.Multigraph V E) (ord : V → ℕ) (LO CP CU : ℕ) (U : ℝ) (st : State) :
    Prop where
  clip : ClipIn (Fintype.card E) LO CP CU U (loF G ord) (capF G) st
  r36 : st.regs 36 = Fintype.card V - 1

lemma cv_clipped (U : ℝ) (k : ℕ) (hk : k < Fintype.card E) :
    cv U (loF G ord k) (capF G k) = clipped G ord U (eqE E ⟨k, hk⟩) := by
  rw [cv_eq]; simp [loF, capF, hk, clipped, hi]

theorem certPre_run (hw : 1 ≤ w) {LO CP CU : ℕ} {U : ℝ} {st : State}
    (hin : CertIn G ord LO CP CU U st) (hb : CU + Fintype.card E + 1 < 2 ^ w)
    (hLO : LO + Fintype.card E ≤ CU) (hCP : CP + Fintype.card E ≤ CU)
    (hV : Fintype.card V < 2 ^ w) (ω : ℕ → Bool) :
    ∃ st1 c0, Run w p certPre st ω st1 c0 ∧
      SelIn (Fintype.card E) CU (certWs G ord U) (((Fintype.card V : ℝ) - 1) * U) st1 ∧
      st1.pos = st.pos ∧ c0 ≤ 60 * Fintype.card E + 13 * Fintype.card V + 30 ∧
      st1.mem = st.mem ∧ (∀ r, 40 ≤ r → st1.regs r = st.regs r) := by
  have h1 := pow_pos_one hw
  set m := Fintype.card E
  set K := Fintype.card V - 1
  have hI := hin.clip
  -- clipped capacities
  set s0 : State := { st with regs := Function.update st.regs 30 0 } with hs0
  have q0 : Run w p (.assign 30 (.const 0)) st ω s0 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 30) (ω := ω) (st := st)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have hI0 : ClipIn m LO CP CU U (loF G ord) (capF G) s0 :=
    ⟨by simpa [s0] using hI.r31, by simp [s0, hI.r32], by simp [s0, hI.r33], by simp [s0, hI.r34],
      by simp [s0, hI.rr10], fun k hk => by simpa [s0] using hI.los k hk,
      fun k hk => by simpa [s0] using hI.caps k hk⟩
  obtain ⟨sc, cc, rc, hIc, hvc, -, hposc, hmemc, hregsc, hrregsc, -, hcc⟩ :=
    clip_loop (p := p) (ω := ω) hw (by omega) hLO hCP m s0 hI0 (by simp [s0])
  -- the mass
  set u1 : State := { sc with rregs := Function.update sc.rregs 15 0 } with hu1
  set u2 : State := { u1 with regs := Function.update u1.regs 35 0 } with hu2
  have p1 : Run w p (.rassign 15 .zero) sc ω u1 2 := by
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 15) (ω := ω) (st := sc)
      (e := .zero) (v := 0) (by simp [RExpr.eval])
  have p2 : Run w p (.assign 35 (.const 0)) u1 ω u2 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 35) (ω := ω) (st := u1)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have h36c : sc.regs 36 = K := by rw [hregsc 36 (by norm_num)]; simpa [s0] using hin.r36
  obtain ⟨sm, cm, rm, h15m, hposm, hmemm, hrmemm, hregsm, hrregsm, hcm⟩ :=
    mul_loop (p := p) (ω := ω) hw (K := K) (U := U) (by omega) K u2 (by simp [u2, u1, h36c])
      (by simp [u2, u1, hIc.rr10]) (by simp [u2]) (by simp [u2, u1])
  -- the selection's registers
  set v1 : State := { sm with regs := Function.update sm.regs 21 m } with hv1
  set v2 : State := { v1 with regs := Function.update v1.regs 22 CU } with hv2
  set v3 : State := { v2 with rregs := Function.update v2.rregs 5 ((K : ℝ) * U) } with hv3
  have hm31 : sm.regs 31 = m := by rw [hregsm 31 (by norm_num)]; simpa [u2, u1] using hIc.r31
  have hm34 : sm.regs 34 = CU := by rw [hregsm 34 (by norm_num)]; simpa [u2, u1] using hIc.r34
  have a1 : Run w p (.assign 21 (.reg 31)) sm ω v1 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 21) (ω := ω) (st := sm)
      (e := .reg 31) (v := m) (by simp [Expr.eval, hm31])
  have a2 : Run w p (.assign 22 (.reg 34)) v1 ω v2 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 22) (ω := ω) (st := v1)
      (e := .reg 34) (v := CU) (by simp [Expr.eval, v1, hm34])
  have a3 : Run w p (.rassign 5 (.reg 15)) v2 ω v3 2 := by
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 5) (ω := ω) (st := v2)
      (e := .reg 15) (v := (K : ℝ) * U) (by simp [RExpr.eval, v2, v1, h15m])
  have hrun : Run w p certPre st ω v3 _ :=
    (q0.seq rc).seq ((p1.seq (p2.seq rm)).seq (a1.seq (a2.seq a3)))
  refine ⟨v3, _, hrun, ⟨by simp [v3, v2, v1], by simp [v3, v2], ?_, length_certWs U, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · have hK1 : ((K : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have : 1 ≤ Fintype.card V := Fintype.card_pos
      simp [K, Nat.cast_sub this]
    simp [v3, hK1]
  · intro k hk
    have hrm : v3.rmem = sc.rmem := by simp [v3, v2, v1, hrmemm, u2, u1]
    rw [hrm, hvc k (by simp [s0]) hk, cv_clipped U k hk]
    simp [certWs, List.getD_eq_getElem?_getD, hk, m]
  · simp [v3, v2, v1, hposm, u2, u1, hposc, s0]
  · omega
  · simp [v3, v2, v1, hmemm, u2, u1, hmemc, s0]
  · intro r hr
    have h21 : r ≠ 21 := by omega
    have h22 : r ≠ 22 := by omega
    simp only [v3, v2, v1, Function.update_of_ne h21, Function.update_of_ne h22]
    rw [hregsm r (by omega)]
    simp only [u2, u1, Function.update_of_ne (show r ≠ 35 by omega)]
    rw [hregsc r (by omega)]
    simp [s0, Function.update_of_ne (show r ≠ 30 by omega)]

/-- **The certificate sampler program has exactly the law `certPMF`** of §6.3: for every pair or
dummy `o`, the probability that the program halts with output `o` (read through `toE`) is exactly
`certPMF … o`. -/
theorem certProg_law (hw : 1 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    (hV : 1 < Fintype.card V) {LO CP CU : ℕ} {U : ℝ} (hU : 0 < U) {st : State}
    (hin : CertIn G ord LO CP CU U st) (hb : CU + Fintype.card E + 1 < 2 ^ w)
    (hLO : LO + Fintype.card E ≤ CU) (hCP : CP + Fintype.card E ≤ CU)
    (hVw : Fintype.card V < 2 ^ w) (o : Option E) :
    coins (ProgOut w p certProg st (toE ∘ outSel) o) = certPMF hinj hloop hsimple hV hU o := by
  have hv := valid_cert (G := G) (ord := ord) hinj hloop hsimple hU
  refine law_exact (A := 33)
    (B := 60 * Fintype.card E + 80 + (60 * Fintype.card E + 13 * Fintype.card V + 30) + 1)
    (hasLaw_certR hinj hloop hsimple hV hU) (EBits_certR hinj hloop hsimple hU)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)) (fun N => ?_) o
  exact refines_seq_pre (fun ω => by
      obtain ⟨st1, c0, h1, h2, h3, h4, -⟩ := certPre_run (p := p) hw hin hb hLO hCP hVw ω
      exact ⟨st1, c0, h1, h2, h3, h4⟩)
    (fun st1 hP => refines_map toE (selProg_refines hw hb hv hP N))

/-- **Expected cost of the certificate sampler**: `O(m + n)` operations, on the event that fewer
than `N` bits are read (for every `N`). -/
theorem certProg_cost (hw : 1 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    (hV : 1 < Fintype.card V) {LO CP CU : ℕ} {U : ℝ} (hU : 0 < U) {st : State}
    (hin : CertIn G ord LO CP CU U st) (hb : CU + Fintype.card E + 1 < 2 ^ w)
    (hLO : LO + Fintype.card E ≤ CU) (hCP : CP + Fintype.card E ≤ CU)
    (hVw : Fintype.card V < 2 ^ w) (N : ℕ) :
    ∫⁻ ω, (Bad (certR G ord U) st.pos N)ᶜ.indicator (haltCost w p certProg st) ω ∂coins ≤
      33 * (2 * Fintype.card E) +
        ((60 * Fintype.card E + 80 + (60 * Fintype.card E + 13 * Fintype.card V + 30) + 1 : ℕ) :
          ℝ≥0∞) := by
  have hv := valid_cert (G := G) (ord := ord) hinj hloop hsimple hU
  have hR : Refines w p certProg st (certR G ord U) (toE ∘ outSel) N 33
      (60 * Fintype.card E + 80 + (60 * Fintype.card E + 13 * Fintype.card V + 30) + 1) :=
    refines_seq_pre (fun ω => by
        obtain ⟨st1, c0, h1, h2, h3, h4, -⟩ := certPre_run (p := p) hw hin hb hLO hCP hVw ω
        exact ⟨st1, c0, h1, h2, h3, h4⟩)
      (fun st1 hP => refines_map toE (selProg_refines hw hb hv hP N))
  refine (refines_cost (hasLaw_certR hinj hloop hsimple hV hU).1 hR).trans ?_
  have hE := EBits_certR hinj hloop hsimple hU (G := G) (ord := ord)
  push_cast
  gcongr

end CertProg

/-! ### Machine level: the `t` choices of the process -/

/-- A choice as a word: `0` for the dummy, `j + 1` for index `j`. -/
def enc : Option ℕ → ℕ
  | none => 0
  | some j => j + 1

/-- Decoding. -/
def dec (x : ℕ) : Option ℕ := if x = 0 then none else some (x - 1)

lemma dec_enc (o : Option ℕ) : dec (enc o) = o := by cases o <;> simp [enc, dec]

lemma regs25_of_outSel {st : State} {o : Option ℕ} (h : outSel st = o) :
    st.regs 25 = enc o := by
  subst h
  unfold outSel
  by_cases h0 : st.regs 25 = 0
  · simp [h0, enc]
  · simp only [h0, ↓reduceIte, enc]; omega

/-- One choice: restore `R` (real register `16`), select, record the choice at `OUT + i`
(`OUT, i` in registers `41, 40`). -/
def choiceBody : Stmt :=
  .seq (.rassign 5 (.reg 16))
  (.seq selProg
  (.seq (.store (.bin .add (.reg 41) (.reg 40)) (.reg 25))
  (.assign 40 (.bin .add (.reg 40) (.const 1)))))

/-- `t` choices (`t` in register `42`). -/
def choiceLoop : Stmt := .loop (.bin .lt (.reg 40) (.reg 42)) choiceBody

/-- Invariant of the choice loop at choice `i`. -/
structure ChInv (t OUT m WS : ℕ) (ws : List ℝ) (R : ℝ) (i : ℕ) (st : State) : Prop where
  r40 : st.regs 40 = i
  r41 : st.regs 41 = OUT
  r42 : st.regs 42 = t
  r21 : st.regs 21 = m
  r22 : st.regs 22 = WS
  rr16 : st.rregs 16 = R
  len : ws.length = m
  ws : ∀ k < m, st.rmem (WS + k) = ws.getD k 0

/-- **The choice loop refines `t` independent selections.** -/
theorem choice_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {t OUT m WS : ℕ} {ws : List ℝ} {R : ℝ}
    (hm : WS + m + 1 < 2 ^ w) (hO : OUT + t < 2 ^ w) (hv : Valid ws R) :
    ∀ (r i : ℕ) (st : State) (l : List (Option ℕ)) (n : ℕ), ChInv t OUT m WS ws R i st →
      i + r = t → iidR (selR 0 ws R) r (shift st.pos ω) = some (l, n) →
      ∃ st' c, Run w p choiceLoop st ω st' c ∧ l.length = r ∧
        (∀ k < r, st'.mem (OUT + (i + k)) = enc (l.getD k none)) ∧
        (∀ a, a < OUT + i → st'.mem a = st.mem a) ∧ st'.pos = st.pos + n ∧
        c ≤ 33 * n + (60 * m + 100) * r + 4
  | 0, i, st, l, n, hI, hr, h => by
    simp only [iidR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := pow_pos_one hw
    have hg : (Expr.bin .lt (.reg 40) (.reg 42)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, hI.r40, hI.r42, show i = t by omega]
    exact ⟨st, _, Run.loop_exit hg, rfl, fun k hk => absurd hk (by omega), fun _ _ => rfl,
      by simp, by simp [Expr.size]⟩
  | r + 1, i, st, l, n, hI, hr, h => by
    have h1 := pow_pos_one hw
    have hit : i < t := by omega
    have hOi : OUT + i < 2 ^ w := by omega
    have hi1 : i + 1 < 2 ^ w := by omega
    simp only [iidR] at h
    obtain ⟨a, n1, n2, ha, hm2, rfl⟩ := bind_eq_some.1 h
    obtain ⟨l', hl', rfl⟩ := map_eq_some.1 hm2
    have hg : (Expr.bin .lt (.reg 40) (.reg 42)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, hI.r40, hI.r42, hit, h1]
    set x1 : State := { st with rregs := Function.update st.rregs 5 R } with hx1
    have q1 : Run w p (.rassign 5 (.reg 16)) st ω x1 2 := by
      simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 5) (ω := ω) (st := st)
        (e := .reg 16) (v := R) (by simp [RExpr.eval, hI.rr16])
    have hin1 : SelIn m WS ws R x1 :=
      ⟨by simp [x1, hI.r21], by simp [x1, hI.r22], by simp [x1], hI.len,
        fun k hk => by simpa [x1] using hI.ws k hk⟩
    obtain ⟨x2, c2, q2, hout2, hpos2, hc2, hf2⟩ :=
      selProg_run (p := p) hw hm hv hin1 (by simpa [x1] using ha)
    have h25 := regs25_of_outSel hout2
    have hx2r : ∀ r', ¬ selW r' → x2.regs r' = st.regs r' := fun r' h' => by
      rw [hf2.regs r' h']
    have h40 : x2.regs 40 = i := by rw [hx2r 40 (by simp [selW]), hI.r40]
    have h41 : x2.regs 41 = OUT := by rw [hx2r 41 (by simp [selW]), hI.r41]
    set x3 : State := { x2 with mem := Function.update x2.mem (OUT + i) (enc a)
                                touched := x2.touch (OUT + i) } with hx3
    set x4 : State := { x3 with regs := Function.update x3.regs 40 (i + 1) } with hx4
    have q3 : Run w p (.store (.bin .add (.reg 41) (.reg 40)) (.reg 25)) x2 ω x3 5 := by
      simpa [Expr.size] using Run.store (w := w) (p := p) (ω := ω) (st := x2)
        (a := .bin .add (.reg 41) (.reg 40)) (e := .reg 25) (x := OUT + i) (v := enc a)
        (by simp [Expr.eval, BinOp.eval, h40, h41, hOi]) (by simp [Expr.eval, h25])
    have q4 : Run w p (.assign 40 (.bin .add (.reg 40) (.const 1))) x3 ω x4 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 40) (ω := ω) (st := x3)
        (e := .bin .add (.reg 40) (.const 1)) (v := i + 1)
        (by simp [Expr.eval, BinOp.eval, x3, h40, h1, hi1])
    have hI4 : ChInv t OUT m WS ws R (i + 1) x4 := by
      refine ⟨by simp [x4], by simp [x4, x3, h41], ?_, ?_, ?_, ?_, hI.len, fun k hk => ?_⟩
      · simp [x4, x3]; rw [hx2r 42 (by simp [selW]), hI.r42]
      · simp [x4, x3]; rw [hx2r 21 (by simp [selW]), hI.r21]
      · simp [x4, x3]; rw [hx2r 22 (by simp [selW]), hI.r22]
      · simp [x4, x3]; rw [hf2.rregs 16 (by simp [selRW])]; simp [x1, hI.rr16]
      · simp [x4, x3]; rw [hf2.rmem]; simpa [x1] using hI.ws k hk
    have hpos4 : x4.pos = st.pos + n1 := by simp [x4, x3, hpos2, x1]
    obtain ⟨st', c', hr', hlen', hmem', hlow', hpos', hc'⟩ :=
      choice_loop hw hm hO hv r (i + 1) x4 l' n2 hI4 (by omega)
        (by rw [hpos4, ← shift_shift]; exact hl')
    have hx2m : x2.mem = st.mem := by rw [hf2.mem]
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq (q2.seq (q3.seq q4))) hr',
      by simp [hlen'], fun k hk => ?_, fun b hb => ?_, by rw [hpos', hpos4]; ring, ?_⟩
    · rcases k with _ | k
      · rw [add_zero, hlow' _ (by omega)]
        simp [x4, x3]
      · have := hmem' k (by omega)
        rw [show OUT + (i + (k + 1)) = OUT + (i + 1 + k) by ring, this]
        simp
    · rw [hlow' _ (by omega)]
      simp [x4, x3, Function.update_of_ne (show b ≠ OUT + i by omega), hx2m]
    · have hmul : (60 * m + 100) * (r + 1) = (60 * m + 100) * r + (60 * m + 100) := by ring
      simp only [Expr.size] at hc' ⊢
      omega

/-- The independent repetitions commute with mapping the outputs. -/
lemma iidPMF_map {α β : Type} (f : α → β) (μ : PMF α) :
    ∀ t, (iidPMF μ t).map (List.map f) = iidPMF (μ.map f) t
  | 0 => by simp [iidPMF, PMF.pure_map]
  | t + 1 => by
    simp only [iidPMF]
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext a
    rw [Function.comp_apply, ← iidPMF_map f μ t, PMF.map_comp, PMF.map_comp]
    congr 1

/-- The recorded choices, decoded. -/
def rawChoices (OUT t : ℕ) (st : State) : List (Option ℕ) :=
  (List.range t).map fun k => dec (st.mem (OUT + k))

lemma rawChoices_eq {OUT t : ℕ} {st : State} {l : List (Option ℕ)} (hlen : l.length = t)
    (h : ∀ k < t, st.mem (OUT + (0 + k)) = enc (l.getD k none)) : rawChoices OUT t st = l := by
  apply List.ext_getElem (by simp [rawChoices, hlen])
  intro k h1 h2
  simp only [rawChoices, List.getElem_map, List.getElem_range]
  have hk : k < t := by simpa [rawChoices] using h1
  rw [show OUT + k = OUT + (0 + k) by ring, h k hk, dec_enc]
  simp [List.getD_eq_getElem?_getD, h2]

section ProcProg

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
variable {G : Graph.Multigraph V E} {ord : V → ℕ}

/-- **The `t` choices of §6.3 on the machine**: the certificate preparation once (clipped
capacities, `(n−1)U`), then `t` sequential selections, the `i`-th recorded at word memory `OUT + i`
(`OUT, t` in registers `41, 42`). -/
def procProg : Stmt :=
  .seq certPre (.seq (.rassign 16 (.reg 5)) (.seq (.assign 40 (.const 0)) choiceLoop))

/-- The recorded choices, as pairs or dummies. -/
def outChoices (OUT t : ℕ) : State → List (Option E) := List.map toE ∘ rawChoices OUT t

/-- Input of `procProg`. -/
structure ProcIn (G : Graph.Multigraph V E) (ord : V → ℕ) (LO CP CU OUT t : ℕ) (U : ℝ)
    (st : State) : Prop where
  cert : CertIn G ord LO CP CU U st
  r41 : st.regs 41 = OUT
  r42 : st.regs 42 = t

theorem procProg_refines (hw : 1 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    {LO CP CU OUT t : ℕ} {U : ℝ} (hU : 0 < U) {st : State}
    (hin : ProcIn G ord LO CP CU OUT t U st) (hb : CU + Fintype.card E + 1 < 2 ^ w)
    (hLO : LO + Fintype.card E ≤ CU) (hCP : CP + Fintype.card E ≤ CU)
    (hVw : Fintype.card V < 2 ^ w) (hO : OUT + t < 2 ^ w) (N : ℕ) :
    Refines w p procProg st
      (Reader.map (List.map (toE (E := E))) (iidR (selR 0 (certWs G ord U) (((Fintype.card V : ℝ) - 1) * U)) t))
      (outChoices OUT t) N 33
      ((60 * Fintype.card E + 100) * t + 10 + (60 * Fintype.card E + 13 * Fintype.card V + 30) + 1) := by
  have hv := valid_cert (G := G) (ord := ord) hinj hloop hsimple hU
  have h1 := pow_pos_one hw
  set R := ((Fintype.card V : ℝ) - 1) * U
  refine refines_seq_pre (P := fun st1 => SelIn (Fintype.card E) CU (certWs G ord U) R st1 ∧
      st1.mem = st.mem ∧ ∀ r, 40 ≤ r → st1.regs r = st.regs r)
    (fun ω => by
      obtain ⟨st1, c0, h1, h2, h3, h4, h5, h6⟩ := certPre_run (p := p) hw hin.cert hb hLO hCP hVw ω
      exact ⟨st1, c0, h1, ⟨h2, h5, h6⟩, h3, h4⟩) (fun st1 hP => refines_map _ ?_)
  obtain ⟨hsel, -, hreg⟩ := hP
  intro ω l n h _
  set y1 : State := { st1 with rregs := Function.update st1.rregs 16 R } with hy1
  set y2 : State := { y1 with regs := Function.update y1.regs 40 0 } with hy2
  have q1 : Run w p (.rassign 16 (.reg 5)) st1 ω y1 2 := by
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 16) (ω := ω) (st := st1)
      (e := .reg 5) (v := R) (by simp [RExpr.eval, hsel.r5])
  have q2 : Run w p (.assign 40 (.const 0)) y1 ω y2 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 40) (ω := ω) (st := y1)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have hI : ChInv t OUT (Fintype.card E) CU (certWs G ord U) R 0 y2 :=
    ⟨by simp [y2], by simp [y2, y1, hreg 41 (by norm_num), hin.r41],
      by simp [y2, y1, hreg 42 (by norm_num), hin.r42], by simp [y2, y1, hsel.r21],
      by simp [y2, y1, hsel.r22], by simp [y2, y1], hsel.len,
      fun k hk => by simpa [y2, y1] using hsel.ws k hk⟩
  obtain ⟨st', c, hr, hlen, hmem, -, -, hc⟩ :=
    choice_loop (p := p) hw hb hO hv t 0 y2 l n hI (by simp) (by simpa [y2, y1] using h)
  refine ⟨st', _, q1.seq (q2.seq hr), rawChoices_eq hlen hmem, ?_⟩
  omega

/-- **The choices recorded by the machine have exactly the law of `t` independent certificate
choices** `iidPMF (certPMF …) t`. -/
theorem procProg_law (hw : 1 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    (hV : 1 < Fintype.card V) {LO CP CU OUT t : ℕ} {U : ℝ} (hU : 0 < U) {st : State}
    (hin : ProcIn G ord LO CP CU OUT t U st) (hb : CU + Fintype.card E + 1 < 2 ^ w)
    (hLO : LO + Fintype.card E ≤ CU) (hCP : CP + Fintype.card E ≤ CU)
    (hVw : Fintype.card V < 2 ^ w) (hO : OUT + t < 2 ^ w) (l : List (Option E)) :
    coins (ProgOut w p procProg st (outChoices OUT t) l) =
      iidPMF (certPMF hinj hloop hsimple hV hU) t l := by
  have hv := valid_cert (G := G) (ord := ord) hinj hloop hsimple hU
  have hsel := hasLaw_selR _ 0 _ hv
  have hlaw := hasLaw_map (List.map (toE (E := E))) (hasLaw_iidR hsel t)
  rw [iidPMF_map, selPMF_cert hinj hloop hsimple hV hU] at hlaw
  have hE : EBits (Reader.map (List.map (toE (E := E)))
      (iidR (selR 0 (certWs G ord U) (((Fintype.card V : ℝ) - 1) * U)) t)) ≤
      t * (2 * (certWs G ord U).length) := by
    rw [EBits_map _ (hasLaw_iidR hsel t)]
    exact EBits_iidR hsel (EBits_selR _ 0 _ hv) t
  exact law_exact hlaw hE
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top t)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)))
    (fun N => procProg_refines hw hinj hloop hsimple hU hin hb hLO hCP hVw hO N) l

variable (L : ℕ) in
open Classical in
/-- **The forest state of the process, from the machine's choices, has exactly the law
`lawAt G L (certPMF …) t` of §6.3**: summing the probabilities of the recorded choice sequences
that fold (`choose`, inserting each choice into the first forest that separates its ends) to a
given state `s`. -/
theorem procProg_state_law (hw : 1 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    (hV : 1 < Fintype.card V) {LO CP CU OUT t : ℕ} {U : ℝ} (hU : 0 < U) {st : State}
    (hin : ProcIn G ord LO CP CU OUT t U st) (hb : CU + Fintype.card E + 1 < 2 ^ w)
    (hLO : LO + Fintype.card E ≤ CU) (hCP : CP + Fintype.card E ≤ CU)
    (hVw : Fintype.card V < 2 ^ w) (hO : OUT + t < 2 ^ w) (s : PState E) :
    ∑' l : List (Option E), (if s = runChoices G L PState.empty l then
        coins (ProgOut w p procProg st (outChoices OUT t) l) else 0) =
      lawAt G L (certPMF hinj hloop hsimple hV hU) t s := by
  simp_rw [procProg_law hw hinj hloop hsimple hV hU hin hb hLO hCP hVw hO]
  rw [← lawFrom_empty, ← iid_map_run, PMF.map_apply]

/-- **Expected cost of the machine choices**: `33 · 2 m t + O(m t + n)` operations, i.e.
`O(m t + n)`, on the event that fewer than `N` bits are read (for every `N`). -/
theorem procProg_cost (hw : 1 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    (_hV : 1 < Fintype.card V) {LO CP CU OUT t : ℕ} {U : ℝ} (hU : 0 < U) {st : State}
    (hin : ProcIn G ord LO CP CU OUT t U st) (hb : CU + Fintype.card E + 1 < 2 ^ w)
    (hLO : LO + Fintype.card E ≤ CU) (hCP : CP + Fintype.card E ≤ CU)
    (hVw : Fintype.card V < 2 ^ w) (hO : OUT + t < 2 ^ w) (N : ℕ) :
    ∫⁻ ω, (Bad (Reader.map (List.map (toE (E := E)))
        (iidR (selR 0 (certWs G ord U) (((Fintype.card V : ℝ) - 1) * U)) t)) st.pos N)ᶜ.indicator
        (haltCost w p procProg st) ω ∂coins ≤
      33 * (t * (2 * Fintype.card E)) + (((60 * Fintype.card E + 100) * t + 10 +
        (60 * Fintype.card E + 13 * Fintype.card V + 30) + 1 : ℕ) : ℝ≥0∞) := by
  have hv := valid_cert (G := G) (ord := ord) hinj hloop hsimple hU
  have hsel := hasLaw_selR _ 0 _ hv
  refine (refines_cost (hasLaw_map _ (hasLaw_iidR hsel t)).1
    (procProg_refines hw hinj hloop hsimple hU hin hb hLO hCP hVw hO N)).trans ?_
  have hE : EBits (Reader.map (List.map (toE (E := E)))
      (iidR (selR 0 (certWs G ord U) (((Fintype.card V : ℝ) - 1) * U)) t)) ≤
      t * (2 * Fintype.card E) := by
    rw [EBits_map _ (hasLaw_iidR hsel t)]
    simpa [length_certWs] using EBits_iidR hsel (EBits_selR _ 0 _ hv) t
  push_cast
  gcongr

end ProcProg

end Machine

end

end ExactMinCut.Section06.ForestProgram

import Mathlib
import ExactMinCut.AggProgram
import ExactMinCut.AggCanon
import ExactMinCut.Section06.TieWeights

/-!
# The rank-labelled aggregation data, its specification, and the machine output

Paper reference: §6.1 ("aggregate parallel edges into pairs"), §6.2.

* **Rank-labelled data** (`pairG`, `pairC`, `cC`, `origC`). Pair `k` is the `k`-th first
  occurrence of a sorted endpoint pair. Original `a` is the `a`-th non-loop edge. Pair
  capacities are the sums `psum`. **`aggSpec_canon`** shows that these data meet
  `MachineBaseInst.AggSpec`: they are exactly the labels `AggProgram.aggProg` writes.
* **Output lemmas** (`memF_ZE`, `memF_PR`, `rmemF_CAP`, `rmemF_lt`). After `aggProg` the memory
  holds exactly the inputs of `TieWeights.sec6Raw2_law_tie`: pair ends at `C.ZE + (e+e)`, pair
  capacities at real `e`, the pair table at `PR`, the original capacities at `CAP`.
* **`MEnv`**: a machine environment for one instance. It carries the word size and the
  Section 6 layout (the numeric hypotheses of `sec6Raw2_law_tie` for the rank-labelled pair
  graph), the aggregation layout `ALay`, and a start state `Y`. `Y` holds the instance's edges at
  `IB` and `RB`, the table `Tab PT` and the real `1` at `C.ONEA`. `progOf E` is `aggProg`
  followed by the machine Section 6 program, and `machLaw E` is its decoded output law.
* **`machine_base_law`**: on every instance with `λ > 0` and every `MEnv`, `machLaw E` is
  `B.μ.map some` for a pair-graph tree law `B` with the common guarantee `1/200`. The proof uses
  `aggProg_run`, then `Section6Raw.prefix_law`, then `sec6Raw2_law_tie`, then
  `MachineBaseInst.base_of_tie_law`. Connectivity comes from `AggCanon.hex_of_aggSpec`.
* **`selProg`, `selProg_law`**: the selection built from an environment `env`. On every
  instance with `λ > 0` that `env` covers, the base family `B0 (selProg env)` is the relabelled
  law of a `B` with `machLaw E = B.μ.map some`, i.e. the law of the actual machine run.
  `main_machineAgg` is the main theorem with this base family.

**Not done.**
* `Tab PT m` (`BaseProgram.Tab`) asks for `PT + j` to hold `(Fintype.equivFin (Fin m)).symm j`.
  That permutation comes from `Trunc.out` (choice), so no program can be proved to write it.
  `MEnv` therefore takes the table in the start state as a hypothesis (`htab`). Removing it
  needs an upstream change: index the pairs of `ForestProgram`/`BaseProgram` by the identity
  order on `Fin m` instead of `eqE`.
* Nothing builds an `MEnv` from a top-level word-size bound. That needs concrete addresses for
  every Section 6 region as functions of `(nv, M, w)`, and a start state produced by the
  recursion's machine (the instance's edge array at `IB`/`RB`). The environment `env` is a
  parameter.

-/

namespace ExactMinCut.AggProvider

open Finset Classical ExactMinCut.Graph ExactMinCut.Model ExactMinCut.AggProgram
  ExactMinCut.MachineBaseInst

noncomputable section

/-! ### The rank-labelled (constructive) aggregation data -/

section Canon

variable {nv M : ℕ} (H : Multigraph (Fin nv) (Fin M))

/-- The number of pairs: first occurrences of a sorted endpoint pair among non-loop edges. -/
abbrev mC : ℕ := rk (IsF H) M
/-- The number of originals: the non-loop edges. -/
abbrev moC : ℕ := rk (NL H) M

lemma slF_spec (k : Fin (mC H)) :
    sl (IsF H) k < M ∧ IsF H (sl (IsF H) k) ∧ rk (IsF H) (sl (IsF H) k) = k := sl_lt _ k.isLt

lemma slN_spec (a : Fin (moC H)) :
    sl (NL H) a < M ∧ NL H (sl (NL H) a) ∧ rk (NL H) (sl (NL H) a) = a := sl_lt _ a.isLt

lemma capx_nonneg (x : ℕ) : 0 ≤ capx H x := by
  unfold capx; split_ifs
  · exact H.cap_nonneg _
  · exact le_rfl

lemma ends_val {x : ℕ} (hx : x < M) :
    ((H.ends ⟨x, hx⟩).1 : ℕ) = eu H x ∧ ((H.ends ⟨x, hx⟩).2 : ℕ) = ev H x := by
  simp [eu, ev, hx]

/-- **The pair graph** with rank labels: pair `k` is the `k`-th first occurrence of a sorted
endpoint pair; its ends are that pair (sorted), its capacity the sum over its originals. -/
def pairG : Multigraph (Fin nv) (Fin (mC H)) where
  ends k := (⟨(ky H (sl (IsF H) k)).1, by
      have := ky_lt H (slF_spec H k).2.1.1; omega⟩,
    ⟨(ky H (sl (IsF H) k)).2, (ky_lt H (slF_spec H k).2.1.1).2⟩)
  cap k := psum H M k
  cap_nonneg k := sum_nonneg fun x _ => by
    split_ifs
    · exact capx_nonneg H x
    · exact le_rfl

/-- The pair of original `a` (the `a`-th non-loop edge): its pair id. -/
def pairC (a : Fin (moC H)) : Fin (mC H) :=
  ⟨pid H (sl (NL H) a), pid_lt H (slN_spec H a).2.1 (slN_spec H a).1⟩

/-- The capacity of original `a`. -/
def cC (a : Fin (moC H)) : ℝ := capx H (sl (NL H) a)

/-- Original `a` is the `a`-th non-loop edge (rank among non-loop edges). -/
def origC : Fin (moC H) ↪ Fin M :=
  ⟨fun a => ⟨sl (NL H) a, (slN_spec H a).1⟩, fun a b h => by
    have h' : sl (NL H) a = sl (NL H) b := congrArg Fin.val h
    apply Fin.ext
    rw [← (slN_spec H a).2.2, ← (slN_spec H b).2.2, h']⟩

lemma sl_pid {x : ℕ} (hx : NL H x) : sl (IsF H) (pid H x) = fk H (ky H x) :=
  sl_rk _ (fk_spec H hx).2.2.2

lemma pairG_ends_val (k : Fin (mC H)) :
    (((pairG H).ends k).1 : ℕ) = (ky H (sl (IsF H) k)).1 ∧
      (((pairG H).ends k).2 : ℕ) = (ky H (sl (IsF H) k)).2 := ⟨rfl, rfl⟩

lemma ky_pairC (a : Fin (moC H)) :
    ky H (sl (IsF H) (pairC H a)) = ky H (sl (NL H) a) := by
  have hx := (slN_spec H a).2.1
  show ky H (sl (IsF H) (pid H (sl (NL H) a))) = _
  rw [sl_pid H hx]; exact (fk_spec H hx).2.1

lemma cC_pos (hpos : ∀ e, 0 < H.cap e) (a : Fin (moC H)) : 0 < cC H a := by
  unfold cC capx; rw [dite_eq_left (slN_spec H a).1]; exact hpos _

/-- **The rank-labelled aggregation data meet the specification** `AggSpec`. -/
theorem aggSpec_canon : AggSpec H (pairG H) (pairC H) (cC H) (origC H) where
  ends a := by
    have hx := (slN_spec H a).2.1
    have hxM := (slN_spec H a).1
    obtain ⟨e1, e2⟩ := ends_val H hxM
    obtain ⟨g1, g2⟩ := pairG_ends_val H (pairC H a)
    rw [ky_pairC] at g1 g2
    simp only [ky] at g1 g2
    have ho : origC H a = ⟨sl (NL H) a, hxM⟩ := rfl
    rw [ho]
    by_cases hle : eu H (sl (NL H) a) ≤ ev H (sl (NL H) a)
    · left
      rw [min_eq_left hle] at g1; rw [max_eq_right hle] at g2
      exact Prod.ext (Fin.ext (g1.trans e1.symm)) (Fin.ext (g2.trans e2.symm))
    · right
      push Not at hle
      rw [min_eq_right hle.le] at g1; rw [max_eq_left hle.le] at g2
      exact Prod.ext (Fin.ext (g1.trans e2.symm)) (Fin.ext (g2.trans e1.symm))
  cap a := by
    unfold cC capx; rw [dite_eq_left (slN_spec H a).1]; rfl
  loop x hx := by
    by_contra hne
    have hN : NL H x := ⟨x.isLt, by
      obtain ⟨e1, e2⟩ := ends_val H x.isLt
      intro h; apply hne; apply Fin.ext; rw [e1, e2]; exact h⟩
    have ha : rk (NL H) x < moC H := rk_lt _ hN x.isLt
    apply hx ⟨rk (NL H) x, ha⟩
    apply Fin.ext
    show sl (NL H) (rk (NL H) x) = x
    exact sl_rk _ hN
  loopless k := by
    have := ky_lt H (slF_spec H k).2.1.1
    intro h
    have h' := congrArg Fin.val h
    rw [(pairG_ends_val H k).1, (pairG_ends_val H k).2] at h'
    omega
  simple := by
    intro e f hef
    obtain ⟨he1, he2⟩ := pairG_ends_val H e
    obtain ⟨hf1, hf2⟩ := pairG_ends_val H f
    have hye := slF_spec H e
    have hyf := slF_spec H f
    have le := ky_lt H hye.2.1.1
    have lf := ky_lt H hyf.2.1.1
    rcases hef with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have k1 := congrArg Fin.val h1
      have k2 := congrArg Fin.val h2
      rw [he1, hf1] at k1; rw [he2, hf2] at k2
      have hk : ky H (sl (IsF H) e) = ky H (sl (IsF H) f) := Prod.ext k1 k2
      have hyy : sl (IsF H) e = sl (IsF H) f := by
        rcases lt_trichotomy (sl (IsF H) e) (sl (IsF H) f) with hl | hl | hl
        · exact absurd hk (hyf.2.1.2 _ hl hye.2.1.1)
        · exact hl
        · exact absurd hk.symm (hye.2.1.2 _ hl hyf.2.1.1)
      apply Fin.ext
      rw [← hye.2.2, ← hyf.2.2, hyy]
    · have k1 := congrArg Fin.val h1
      have k2 := congrArg Fin.val h2
      rw [he1, hf2] at k1; rw [he2, hf1] at k2
      omega
  surj k := by
    have hy := slF_spec H k
    refine ⟨⟨rk (NL H) (sl (IsF H) k), rk_lt _ hy.2.1.1 hy.1⟩, ?_⟩
    apply Fin.ext
    show pid H (sl (NL H) (rk (NL H) (sl (IsF H) k))) = k
    rw [sl_rk _ hy.2.1.1, pid_of_IsF H hy.2.1, hy.2.2]
  pcap k := by
    show psum H M k = ∑ a ∈ univ.filter (fun a => pairC H a = k), cC H a
    unfold psum
    rw [← sum_filter]
    refine sum_bij' (fun x hx => ⟨rk (NL H) x, by
        simp only [mem_filter, mem_range] at hx; exact rk_lt _ hx.2.1 hx.1⟩)
      (fun a _ => sl (NL H) a) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_range] at hx
      simp only [mem_filter, mem_univ, true_and]
      apply Fin.ext
      show pid H (sl (NL H) (rk (NL H) x)) = k
      rw [sl_rk _ hx.2.1, hx.2.2]
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      simp only [mem_filter, mem_range]
      exact ⟨(slN_spec H a).1, (slN_spec H a).2.1, congrArg Fin.val ha⟩
    · intro x hx
      simp only [mem_filter, mem_range] at hx
      exact sl_rk _ hx.2.1
    · intro a _
      exact Fin.ext (slN_spec H a).2.2
    · intro x hx
      simp only [mem_filter, mem_range] at hx
      unfold cC
      rw [sl_rk _ hx.2.1]

end Canon

/-! ### The aggregation program's output is the canonical data -/

section Out

variable {nv M : ℕ} (H : Multigraph (Fin nv) (Fin M)) {TB ZE PR CAP : ℕ} {M0 : ℕ → ℕ}
  {R0 : ℕ → ℝ}

lemma memF_ZE (hW : WReg nv M TB ZE PR) (k : Fin (mC H)) :
    memF H TB ZE PR M0 M (ZE + (k + k)) = ((pairG H).ends k).1 ∧
      memF H TB ZE PR M0 M (ZE + (k + k) + 1) = ((pairG H).ends k).2 := by
  have hk := k.isLt
  have hm := rkF_le H M
  have hmC : mC H = rk (IsF H) M := rfl
  have htz := hW.tz
  constructor
  · unfold memF
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show ZE + (k + k) - ZE = 2 * k by omega,
      ite_eq_left (by omega), show 2 * (k : ℕ) / 2 = k by omega]
    rfl
  · unfold memF
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show ZE + (k + k) + 1 - ZE = 2 * k + 1 by omega, ite_eq_right (by omega),
      show (2 * (k : ℕ) + 1) / 2 = k by omega]
    rfl

lemma memF_PR (hW : WReg nv M TB ZE PR) (a : Fin (moC H)) :
    memF H TB ZE PR M0 M (PR + a) = pairC H a := by
  have ha := a.isLt
  have hm := rkN_le H M
  have hmF := rkF_le H M
  have hmC : moC H = rk (NL H) M := rfl
  have htp := hW.tp; have hzp := hW.zp
  unfold memF
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]
  rfl

lemma rmemF_CAP (hcap : M ≤ CAP) {k : ℕ} (hk : k < moC H) :
    rmemF H CAP R0 M (CAP + k) = cC H ⟨k, hk⟩ := by
  have hmF := rkF_le H M
  have hmC : moC H = rk (NL H) M := rfl
  unfold rmemF
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  rfl

lemma pairG_cap_pos (hpos : ∀ e, 0 < H.cap e) (k : Fin (mC H)) : 0 < (pairG H).cap k := by
  have hA := aggSpec_canon H
  rw [hA.pcap k]
  obtain ⟨a, ha⟩ := hA.surj k
  exact sum_pos (fun b _ => cC_pos H hpos b) ⟨a, by simp [ha]⟩

end Out

/-! ### The machine: aggregation followed by Section 6 -/

section Machine

open MeasureTheory ExactMinCut.Section06 ExactMinCut.Section06.ScaleChain
  ExactMinCut.Section06.ScaleChainW ExactMinCut.Section06.Section6Final
  ExactMinCut.Section06.Section6Raw2 ExactMinCut.Section10.DepthRun ExactMinCut.Section10
open ExactMinCut.Section08

variable {nv M : ℕ}

/-- The aggregation program's addresses. -/
def agAP (IB RB TB ZE PR CAP : ℕ) : AP := ⟨IB, RB, TB, ZE, PR, CAP⟩

/-- **The machine environment of a base instance.** The word size, the Section 6 layout
(the hypotheses of `TieWeights.sec6Raw2_law_tie` for the rank-labelled pair graph, with
`L = baseLnum nv`, `h = hOf nv C.T`), the aggregation program's layout, and a start state `Y`
holding: the instance's edge ends at `IB` and capacities at `RB` (`hin`, `hrin`), the pair-order
table of `sec6Raw2_law_tie` at `PT` (`htab`), the real constant `1` at `C.ONEA` (`hone`). -/
structure MEnv (H : Multigraph (Fin nv) (Fin M)) where
  w : ℕ
  w₀ : ℕ
  p : Program
  C : CPar
  h : ℕ
  WA : ℕ
  wB : ℕ
  w₁ : ℕ
  w₂ : ℕ
  La : Programs.MAOrd.Lay
  Ab : ℕ
  Bc : ℕ
  Bb : ℕ
  Co : ℕ
  LO : ℕ
  CP : ℕ
  CU : ℕ
  OUT : ℕ
  P : ℕ
  ZU : ℕ
  UA : ℕ
  TU : ℕ
  PT : ℕ
  Ev : ℕ
  Q : ℕ
  TR : ℕ
  B : ℕ
  RO : ℕ
  WS : ℕ
  PR : ℕ
  CAP : ℕ
  Z : ℕ
  SN : ℕ
  IB : ℕ
  RB : ℕ
  TB : ℕ
  a0 : Fin (moC H)
  Y : State
  hh : h = MachineBaseInst.hOf nv C.T
  h21 : w₂ ≤ w₁
  h1w : w₁ ≤ w
  hok : La.ok nv (mC H) w₂
  hC : CLay w w₀ C (mC H) nv (nDraw (LsOf h))
  hWL : WLay w C (mC H) h WA
  hWA : 2 ^ w₀ ≤ WA
  hw : 2 ≤ w
  hCT : (16 * mC H : ℝ) ≤ 2 ^ C.T
  hML : Programs.BoruvkaMSF.MLay wB w₁ nv (mC H) Bc Bb Co Ab Z
  hlMA : ∀ x ∈ regsMA nv (mC H) La, x.2 < 2 ^ w
  hlB : ∀ x ∈ regsB nv (mC H) Bc Bb Co Ab Z, x.2 < 2 ^ w
  hAL : ALay w nv M (agAP IB RB TB C.ZE PR CAP)
  hin : ∀ x < M, Y.mem (IB + (x + x)) = eu H x ∧ Y.mem (IB + (x + x) + 1) = ev H x
  hrin : ∀ x < M, Y.rmem (RB + x) = capx H x
  htab : BaseProgram.Tab PT (mC H) Y.mem
  hPTt : PT + mC H ≤ TB ∨ TB + nv * nv ≤ PT
  hPTz : PT + mC H ≤ C.ZE ∨ C.ZE + 2 * M ≤ PT
  hPTp : PT + mC H ≤ PR ∨ PR + M ≤ PT
  hone : Y.rmem C.ONEA = 1
  hONEm : M ≤ C.ONEA
  hONEc : C.ONEA < CAP ∨ CAP + M ≤ C.ONEA
  hLH : Section6Raw.LH w (mC H) La.LB 0 C.LOB C.HIB LO CP PT (fun _ => 0)
  hTL : Section6Complete.TLay w (moC H) (mC H) PR Z SN Q (fun _ => 0)
  hZEh : 2 ^ w₁ ≤ C.ZE
  hZEw : C.ZE + 2 * mC H < 2 ^ w
  hPTh1 : 2 ^ w₁ ≤ PT
  hPRh1 : 2 ^ w₁ ≤ PR
  hCAPh2 : 2 ^ w₂ ≤ CAP
  hONEh : 2 ^ w₂ ≤ C.ONEA
  hZEsn : C.ZE + (mC H + mC H) ≤ SN ∨ SN + mC H ≤ C.ZE
  hZEq : C.ZE + (mC H + mC H) ≤ Q ∨ Q + moC H ≤ C.ZE
  hPTsn : PT + mC H ≤ SN ∨ SN + mC H ≤ PT
  hPTq : PT + mC H ≤ Q ∨ Q + moC H ≤ PT
  hWAlo : WA < LO ∨ LO + mC H ≤ WA
  hWAcp : WA < CP ∨ CP + mC H ≤ WA
  hWA1 : WA ≠ C.ONEA
  hWAcap : WA < CAP ∨ CAP + moC H ≤ WA
  h1lo : C.ONEA < LO ∨ LO + mC H ≤ C.ONEA
  h1cp : C.ONEA < CP ∨ CP + mC H ≤ C.ONEA
  hCAPlo : CAP + moC H ≤ C.LOB ∨ C.LOB + mC H ≤ CAP
  hCAPhi : CAP + moC H ≤ C.HIB ∨ C.HIB + mC H ≤ CAP
  hCAPl : CAP + moC H ≤ LO ∨ LO + mC H ≤ CAP
  hCAPc : CAP + moC H ≤ CP ∨ CP + mC H ≤ CAP
  hLOh : 2 ^ w₀ ≤ LO
  hCPh : 2 ^ w₀ ≤ CP
  hPTh : C.TB + (C.T + 1) ≤ PT
  hPRh : C.TB + (C.T + 1) ≤ PR
  hCAPh : 2 ^ w₀ ≤ CAP
  hQh : C.TB + (C.T + 1) ≤ Q
  hZE : mC H + mC H ≤ C.ZE
  hb : CU + Fintype.card (Fin (mC H)) + 1 < 2 ^ w
  hLO : LO + Fintype.card (Fin (mC H)) ≤ CU
  hCP : CP + Fintype.card (Fin (mC H)) ≤ CU
  hVw : Fintype.card (Fin nv) < 2 ^ w
  hO : OUT + (Fintype.card (Fin nv) - 1) * baseLnum nv < 2 ^ w
  hLay : Section08.UnionFind.LayoutU w nv (mC H) (baseLnum nv) P ZU UA TU
  h2m : 2 * mC H ≤ PT
  hPO : PT + mC H ≤ OUT
  hOE : OUT + (Fintype.card (Fin nv) - 1) * baseLnum nv ≤ Ev
  hET : Ev + 2 * ((Fintype.card (Fin nv) - 1) * baseLnum nv) ≤ TU
  hbE : Ev + 2 * ((Fintype.card (Fin nv) - 1) * baseLnum nv) + 2 < 2 ^ w
  hPRo : PR + moC H ≤ OUT
  hQo : Q + moC H ≤ OUT
  hCAPo : CAP + moC H ≤ CU
  hQT : Q + moC H ≤ TR
  hnw : nv < 2 ^ w
  hbA : UA + baseLnum nv * mC H + mC H + 1 < 2 ^ w
  hLw : baseLnum nv + 1 < 2 ^ w
  hLB : baseLnum nv ≤ 2 ^ B
  hB1 : 1 ≤ B
  hBw : 2 ^ B < 2 ^ w
  hWS : WS + moC H + 1 < 2 ^ w
  hPR : PR + moC H ≤ RO
  hCAP : CAP + moC H ≤ WS
  hA : UA + baseLnum nv * mC H ≤ RO
  hRO : RO + mC H ≤ TR
  hTR : TR + moC H < 2 ^ w

variable {H : Multigraph (Fin nv) (Fin M)}

/-- **The base program on the machine**: the aggregation program, then Section 6 (the raw prefix
`pre0` and the scale selection and forest stage `preProg … oneProgW`) on its output. -/
def progOf (E : MEnv H) : Stmt :=
  .seq (aggProg (agAP E.IB E.RB E.TB E.C.ZE E.PR E.CAP) nv M)
    (.seq (pre0 nv (mC H) E.C.ZE E.Ab E.Bc E.Bb E.Co E.Z E.La)
      (preProg (mC H) E.La.LB 0 E.C.LOB E.C.HIB E.LO E.CP E.PT (moC H) E.PR E.Z E.SN E.Q E.WA
        (oneProgW E.C (mC H) nv E.h E.WA E.LO E.CP E.CU E.OUT
          ((Fintype.card (Fin nv) - 1) * baseLnum nv) (baseLnum nv) E.P E.ZU E.UA E.TU E.PT E.Ev
          (moC H) E.a0 E.Q E.TR E.B E.RO E.WS E.PR E.CAP)))

/-- **The machine's base law** on the instance: the law of the decoded output tree (a set of
originals, i.e. of non-loop edges of the instance in rank order) of `progOf E` run from `E.Y`. -/
def machLaw (E : MEnv H) : Measure (Option (Finset (Fin (moC H)))) :=
  coins.map (outMap E.w E.p (progOf E) E.Y (BaseTreeProgram.outTree (moC H) E.TR))

/-- The machine's base law on a pair graph with `λ > 0` (the core of `machine_base_law`). -/
theorem machine_base_law_aux (hpos : ∀ x, 0 < H.cap x) (hlamG : 0 < (pairG H).minCut)
    (hex : ∃ T₁, (pairG H).IsSpanningTree T₁) (hVn : 1 < Fintype.card (Fin nv)) (E : MEnv H) :
    ∃ B : TreeLaw (origGraph (pairG H) (pairC H) (cC H) (cC_pos H hpos)),
      HasCommonGuarantee _ B (1 / 200) ∧ machLaw E = B.μ.map some := by
  have hA := aggSpec_canon H
  have hc := cC_pos H hpos
  have : Nonempty (Fin nv) := ⟨⟨0, by rw [Fintype.card_fin] at hVn; omega⟩⟩
  have hAL := E.hAL
  obtain ⟨Y', c, hrun, -, hI⟩ := aggProg_run (p := E.p) hAL E.Y E.hin E.hrin
  obtain ⟨-, -, -, -, hm, hrm, -⟩ := hI
  have hW := hAL.wreg
  have hcapM := hAL.cap
  have hmM := rkF_le H M
  have hmoM := rkN_le H M
  have hmC : mC H = rk (IsF H) M := rfl
  have hmoC : moC H = rk (NL H) M := rfl
  have hmpos : 0 < mC H := by
    obtain ⟨T₁, hT₁⟩ := hex
    have h1 := hT₁.2.2
    rw [Fintype.card_fin] at h1
    obtain ⟨k, -⟩ : T₁.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h0; rw [h0, card_empty] at h1
      rw [Fintype.card_fin] at hVn; omega
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  -- the aggregation output
  have hends : ∀ k : Fin (mC H), Y'.mem (E.C.ZE + (k + k)) = ((pairG H).ends k).1 ∧
      Y'.mem (E.C.ZE + (k + k) + 1) = ((pairG H).ends k).2 := fun k => by
    rw [hm]; exact memF_ZE H hW k
  have hcap0 : ∀ k : Fin (mC H), Y'.rmem k = (pairG H).cap k := fun k => by
    rw [hrm]; exact rmemF_lt M k.isLt
  have hpr : ∀ a : Fin (moC H), Y'.mem (E.PR + a) = pairC H a := fun a => by
    rw [hm]; exact memF_PR H hW a
  have hcaps : ∀ k (hk : k < moC H), Y'.rmem (E.CAP + k) = cC H ⟨k, hk⟩ := fun k hk => by
    rw [hrm]; exact rmemF_CAP H hcapM hk
  have hPTf : ∀ k < mC H, Y'.mem (E.PT + k) = E.Y.mem (E.PT + k) := fun k hk => by
    have := E.hPTt; have := E.hPTz; have := E.hPTp
    rw [hm]; exact memF_out M (by simp [agAP]; omega) (by simp [agAP]; omega)
      (by simp [agAP]; omega)
  have htab : BaseProgram.Tab E.PT (mC H) Y'.mem := fun k hk => by
    rw [hPTf k hk]; exact E.htab k hk
  have hone : Y'.rmem E.C.ONEA = 1 := by
    have := E.hONEc
    rw [hrm, rmemF_out M E.hONEm (by simp [agAP]; omega)]; exact E.hone
  have htabl : ∀ k < mC H, Y'.mem (E.PT + k) < mC H := fun k hk => by
    rw [hPTf k hk, E.htab k hk]; exact Fin.isLt _
  have hprl : ∀ a < moC H, Y'.mem (E.PR + a) < mC H := fun a ha => by
    rw [hpr ⟨a, ha⟩]; exact Fin.isLt _
  have hLH : Section6Raw.LH E.w (mC H) E.La.LB 0 E.C.LOB E.C.HIB E.LO E.CP E.PT Y'.mem :=
    { E.hLH with tab := htabl }
  have hTL : Section6Complete.TLay E.w (moC H) (mC H) E.PR E.Z E.SN E.Q Y'.mem :=
    { E.hTL with pr_lt := hprl }
  have hGpos := pairG_cap_pos H hpos
  have hlaw := TieWeights.sec6Raw2_law_tie (p := E.p) (pairG H) (MachineBaseInst.hOf_pos nv E.C.T |>.trans_eq E.hh.symm)
    E.h21 E.h1w E.La E.hok E.hC E.hWL E.hWA E.hw hA.loopless hA.simple hVn (baseLnum nv) hc
    hA.surj hGpos ⟨_, hex.choose_spec⟩ E.a0 E.hML E.hlMA E.hlB hends hcap0 htab hpr hcaps hone
    E.hZEh E.hZEw E.hPTh1 E.hPRh1 E.hCAPh2 E.hONEh hLH hTL E.hZEsn E.hZEq E.hPTsn E.hPTq E.hWAlo
    E.hWAcp E.hWA1 E.hWAcap E.h1lo E.h1cp E.hCAPlo E.hCAPhi E.hCAPl E.hCAPc E.hLOh E.hCPh E.hPTh
    E.hPRh E.hCAPh E.hQh E.hZE E.hb E.hLO E.hCP E.hVw E.hO E.hLay E.h2m E.hPO E.hOE E.hET E.hbE
    E.hPRo E.hQo E.hCAPo E.hQT E.hnw E.hbA E.hLw E.hLB E.hB1 E.hBw E.hWS E.hPR E.hCAP E.hA E.hRO
    E.hTR
  obtain ⟨T, hTne, hT, ord, hinj, hMA, S, hin, heq⟩ := hlaw
  refine MachineBaseInst.base_of_tie_law (w := E.w) (w₀ := E.w₀) (p := E.p) (pairG H) E.hh E.hC E.hWL E.hWA hA.loopless hA.simple hVn
    hlamG hc hA.surj hA.pcap hGpos E.hCT ⟨T, hTne, hT, ord, hinj, hMA, S, hin, ?_⟩
  unfold machLaw progOf
  rw [Section6Raw.prefix_law hrun]
  exact heq

/-- **The machine's base law has the guarantee.** On every recursion instance `H₀` with `λ > 0`
and positive capacities, with vertices renamed by `e`, for every machine environment: the law
of the decoded output of the actual machine run (aggregation program, then the machine Section 6
program) is `B.μ.map some` for a tree law `B` on the rank-labelled original-edge graph with the
common guarantee `1/200`. -/
theorem machine_base_law {W : Type} [Fintype W] [DecidableEq W] (H₀ : Multigraph W (Fin M))
    (e : W ≃ Fin nv) (hpos : ∀ x, 0 < H₀.cap x) (hlam : 0 < H₀.minCut)
    (E : MEnv (H₀.quotient e)) :
    ∃ B : TreeLaw (origGraph (pairG (H₀.quotient e)) (pairC _) (cC _) (cC_pos _ hpos)),
      HasCommonGuarantee _ B (1 / 200) ∧ machLaw E = B.μ.map some := by
  have hV : 1 < Fintype.card W := one_lt_card_of_minCut_pos hlam
  obtain ⟨hlamG, hex⟩ := AggCanon.hex_of_aggSpec H₀ e (aggSpec_canon _) (cC_pos _ hpos) hlam hV
  have hVn : 1 < Fintype.card (Fin nv) := by rw [← Fintype.card_congr e]; exact hV
  exact machine_base_law_aux hpos hlamG hex hVn E

end Machine

/-! ### The base family produced by machine runs -/

section Select

open MeasureTheory ExactMinCut.Section08 ExactMinCut.Section06

variable {M : ℕ}

/-- A machine environment for an instance: a vertex renaming `W ≃ Fin nv` and a machine
environment (`MEnv`) for the renamed instance. -/
abbrev Env (M : ℕ) : Type 1 :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H₀ : Multigraph W (Fin M)),
    Option (Σ nv : ℕ, Σ e : W ≃ Fin nv, MEnv (H₀.quotient e))

/-- The machine data on an instance built from the rank-labelled aggregation and a pair-graph tree
law. -/
def mkMD {W : Type} [Fintype W] [DecidableEq W] (H₀ : Multigraph W (Fin M)) {nv : ℕ}
    (e : W ≃ Fin nv) (hpos : ∀ x, 0 < H₀.cap x)
    (B : TreeLaw (origGraph (pairG (H₀.quotient e)) (pairC _) (cC _) (cC_pos _ hpos)))
    (hB : HasCommonGuarantee _ B (1 / 200)) : MachData H₀ :=
  ⟨nv, mC _, moC _, e, pairG _, pairC _, cC _, origC _, cC_pos _ hpos, aggSpec_canon _, B, hB⟩

/-- **The selection produced by machine runs.** On an instance with `λ > 0` for which the
environment supplies a machine environment, the machine data whose pair-graph law is the law of
the actual machine run (`machine_base_law`); otherwise `none`. -/
def selProg (env : Env M) (W : Type) [Fintype W] [DecidableEq W] (H₀ : Multigraph W (Fin M))
    (hH : ExactMinCut.Section10.Good H₀) : Option (MachData H₀) :=
  if hlam : 0 < H₀.minCut then
    match env W H₀ with
    | some ⟨_, e, E⟩ =>
      some (mkMD H₀ e hH.2.1 (machine_base_law H₀ e hH.2.1 hlam E).choose
        (machine_base_law H₀ e hH.2.1 hlam E).choose_spec.1)
    | none => none
  else none

/-- **The base family `B0 (selProg env)` is produced by machine runs.** On every instance with
`λ > 0` for which `env` supplies a machine environment `E` (vertex renaming `e`), the base family
is the relabelled law of a pair-graph tree law `B` whose law, wrapped in `some`, is **exactly**
the decoded output law `machLaw E` of the machine program `progOf E` (the aggregation program,
then the machine Section 6 program) run from `E.Y`. -/
theorem selProg_law (env : Env M) {W : Type} [Fintype W] [DecidableEq W]
    (H₀ : Multigraph W (Fin M)) (hH : ExactMinCut.Section10.Good H₀) (hlam : 0 < H₀.minCut)
    {nv : ℕ} {e : W ≃ Fin nv} {E : MEnv (H₀.quotient e)} (henv : env W H₀ = some ⟨nv, e, E⟩) :
    ∃ B : TreeLaw (origGraph (pairG (H₀.quotient e)) (pairC _) (cC _) (cC_pos _ hH.2.1)),
      ∃ hB : HasCommonGuarantee _ B (1 / 200),
        selProg env W H₀ hH = some (mkMD H₀ e hH.2.1 B hB) ∧
        (MachineBaseInst.B0 (selProg env) W H₀ hH).1 = (mkMD H₀ e hH.2.1 B hB).law ∧
        machLaw E = B.μ.map some := by
  have hs : selProg env W H₀ hH = some (mkMD H₀ e hH.2.1
      (machine_base_law H₀ e hH.2.1 hlam E).choose
      (machine_base_law H₀ e hH.2.1 hlam E).choose_spec.1) := by
    unfold selProg; rw [dite_eq_left hlam, henv]
  exact ⟨_, _, hs, MachineBaseInst.B0_some _ hs,
    (machine_base_law H₀ e hH.2.1 hlam E).choose_spec.2⟩

end Select

section Main

open MeasureTheory ExactMinCut.Section08 ExactMinCut.Section10 ExactMinCut.MSTBase
  ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched ExactMinCut.Section10.LevelStopE4
open scoped ENNReal

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **The faithful main theorem with the base family produced by machine runs** (`selProg env`:
on every instance with `λ > 0` that the environment covers, the base law is the law of the
aggregation program followed by the machine Section 6 program, `selProg_law`). -/
theorem main_machineAgg (env : Env m)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ (Fin m) s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLawB (sigmaOf LevelStopE.eId) (mem_idL (m := m))
      (List.finRange m) (MachineBaseInst.B0 (selProg env)) s v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawB (sigmaOf LevelStopE.eId) (mem_idL (m := m))
      (List.finRange m) (MachineBaseInst.B0 (selProg env)) s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawB (sigmaOf LevelStopE.eId) (mem_idL (m := m)) (List.finRange m)
        (MachineBaseInst.B0 (selProg env)) s v G hpos hV).real
          {ω | finalOut G hV r s work W ω = G.minCut} :=
  MachineBaseInst.main_faithful_machineBase (selProg env) s v G hpos hV r work W hwm hW0 hWt hW

end Main

end

end ExactMinCut.AggProvider

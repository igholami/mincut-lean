import Mathlib
import ExactMinCut.Section09.EventGenProgram
import ExactMinCut.Section09.ComputableSchedule
import ExactMinCut.MainTheoremStop

/-!
# The §10 level in an explicit edge order: removing `slotEdge` from the machine interface

`Section09.EventGenProgram.GenIn.ord` asks for the slot-edge table `(slotEdge j : ℕ)` at `OR + j`.
`slotEdge` is defined through `Fintype.equivFin` (a choice), so no machine table can provably equal
it. This file removes that requirement at the machine interface of the event generator and
transports the slot model's objects to an explicit edge order.

**Generator with an arbitrary enumeration.** For any enumeration `e : Fin m ≃ Fin |Fin m|`,
`GenInE e` is `GenIn` with the table `((slotEdgeE e j : Fin m) : ℕ)` (`CompSched.slotEdgeE`). The *same*
machine program `genProg` then writes exactly `CompSched.evsOfE e S h` (`genProgE_triple`), the
event list of the slot model in the order `e`; generation followed by initialisation and the event
loop ends in the encoding of the `e`-order state (`genRunE_triple`).

**The identity order.** For `eId := finCongr (Fintype.card_fin m).symm`, `slotEdgeE eId j = j % m`
(`slotEdgeE_eId`), so the table is the identity: `M (OR + j) = j` (`genInE_of_id`). This table is
computable and needs no choice.

**Transport to the standard order.** With `σ := CompSched.sigmaOf e`, the `e`-order process on `G`
is the image under `σ` of the standard process on the relabelled graph `relabelG G σ` with the
relabelled schedule `relabelS σ S`:
* `stateE_take`: states at every prefix (`relabelSt σ (stOf (relabelG G σ) …)`);
* `meet_relabel`: the stopping test (`StopMain.Meet`) is invariant;
* `bselE_eq`: the `e`-order first meeting batch equals `StopMain.bselS` of the relabelled data;
* `selFE_eq`: the `e`-order selected forest is the `σ`-image of `selF` of the relabelled data;
* `minCut_relabel` (already in `ComputableSchedule`): the relabelled graph has the same cuts.

So every slot-model guarantee proved for all graphs applies, through `relabelG G σ`, to the
identity-order process that the machine generator now writes.

**Not covered here.** The downstream machine stages of the stopping level (`LevelStopLoop`,
`LevelForest`, `LevelStopProg`) are stated for the standard list `evsOf S h`; their `e`-order
versions (in particular an `e`-order `levelStop_run` / `levelStop_faithful`) are not restated.
-/

namespace ExactMinCut.Section10.LevelStopE

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08
open ExactMinCut.Section08.StepProgram ExactMinCut.Section08.RunProgram
open ExactMinCut.Model.Programs.CCLin (T_assign T_store T_seq T_condT T_condF T_nop T_fin)
open ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CompSched
open Finset

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {m : ℕ}

noncomputable section

/-! ### Lists in the order `e` -/

section ListsE

variable [Nonempty (Fin m)] (e : Fin m ≃ Fin (Fintype.card (Fin m))) (S : Schedule (Fin m))

lemma slotEdgeE_mod (k : ℕ) : slotEdgeE e (k % m) = slotEdgeE e k := by
  unfold slotEdgeE
  congr 2
  simp [Fintype.card_fin]

lemma slotEventsE_eq (k x : ℕ) :
    slotEventsE e S k x = tl S k ++ List.replicate x (.occ (slotEdgeE e k)) := by
  simp [slotEventsE, tl, slotBatch, Fintype.card_fin]

lemma evsOfE_fst (h : List ℕ) :
    (h.foldl (fun (s : ℕ × List (Event (Fin m))) x => (s.1 + 1, s.2 ++ slotEventsE e S s.1 x))
      (0, [])).1 = h.length := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih => rw [List.foldl_append]; simp [ih]

lemma evsOfE_snoc (h : List ℕ) (x : ℕ) :
    evsOfE e S (h ++ [x]) = evsOfE e S h ++ slotEventsE e S h.length x := by
  unfold evsOfE; rw [List.foldl_append]; simp [evsOfE_fst]

lemma evsOfE_take_succ (h : List ℕ) {k : ℕ} (hk : k < h.length) :
    evsOfE e S (h.take (k + 1)) = evsOfE e S (h.take k) ++ slotEventsE e S k h[k] := by
  rw [List.take_succ_eq_append_getElem hk, evsOfE_snoc, List.length_take,
    Nat.min_eq_left hk.le]

lemma length_evsOfE_take (h : List ℕ) :
    ∀ j, j ≤ h.length → (evsOfE e S (h.take j)).length =
      ∑ k ∈ range j, (slotEventsE e S k (h.getD k 0)).length
  | 0, _ => by simp [evsOfE]
  | j + 1, hj => by
    rw [evsOfE_take_succ e S h (by omega), List.length_append,
      length_evsOfE_take h j (by omega), sum_range_succ, List.getD_eq_getElem _ _ (by omega)]

lemma length_evsOfE (h : List ℕ) :
    (evsOfE e S h).length = ∑ k ∈ range h.length, (slotEventsE e S k (h.getD k 0)).length := by
  rw [← length_evsOfE_take e S h h.length le_rfl, List.take_length]

lemma length_evsOfE_take_le (h : List ℕ) {j : ℕ} (hj : j ≤ h.length) :
    (evsOfE e S (h.take j)).length ≤ (evsOfE e S h).length := by
  rw [length_evsOfE_take e S h j hj, length_evsOfE]
  exact sum_le_sum_of_subset (range_subset_range.2 hj)

end ListsE

/-! ### Input layout with an arbitrary order table -/

/-- `GenIn` with the slot-edge table in the order `e`. -/
structure GenInE [Nonempty (Fin m)] (e : Fin m ≃ Fin (Fintype.card (Fin m)))
    (S : Schedule (Fin m)) (h : List ℕ) (Ev H TO TL OR : ℕ) (M : ℕ → ℕ) : Prop where
  cnt : ∀ k (hk : k < h.length), M (H + k) = h[k]
  cntLay : H + h.length ≤ Ev
  ord : ∀ j < m, M (OR + j) = ((slotEdgeE e j : Fin m) : ℕ)
  ordLay : OR + m ≤ Ev
  toLay : ∀ k < h.length, k % m = 0 → TO + k / m + 1 < Ev
  trLen : ∀ k < h.length, k % m = 0 →
    M (TO + k / m + 1) = M (TO + k / m) + (S.trees (k / m)).length
  trLay : ∀ k < h.length, k % m = 0 → TL + M (TO + k / m + 1) ≤ Ev
  trDat : ∀ k < h.length, k % m = 0 → ∀ t (ht : t < (S.trees (k / m)).length),
    M (TL + (M (TO + k / m) + t)) = ((S.trees (k / m))[t] : ℕ)

/-! ### One slot -/

section Slot

variable [Nonempty (Fin m)] {e : Fin m ≃ Fin (Fintype.card (Fin m))} {S : Schedule (Fin m)}
  {h : List ℕ} {R M0 : ℕ → ℕ} {Ev H TO TL OR q : ℕ}

theorem treesCondE_triple (hin : GenInE e S h Ev H TO TL OR M0)
    (hR : GenRegs m Ev h.length H TO TL OR R) (hw : 2 < 2 ^ w) (hW : Ev + 2 * q < 2 ^ w)
    {k : ℕ} (hk : k < h.length) {l : List (Event (Fin m))}
    (hq : l.length + (tl S k).length ≤ q) :
    Triple w p ω (fun st => Base R M0 Ev l st ∧ st.regs 35 = k) (.cond isStart treesPart .nop)
      (fun o st => o = .normal ∧ Base R M0 Ev (l ++ tl S k) st ∧ st.regs 35 = k)
      (34 * (tl S k).length + 28) := by
  rintro st ⟨hB, h35⟩
  obtain ⟨r1, r21, r30, r31, r32, r33, r34⟩ := hR
  have hw1 : 1 < 2 ^ w := by omega
  have h1 : st.regs 1 = m := by rw [hB.1 1 (by simp [Scr])]; exact r1
  have h32 : st.regs 32 = TO := by rw [hB.1 32 (by simp [Scr])]; exact r32
  have hkw : k < 2 ^ w := by have := hin.cntLay; omega
  have hmodw : k % m < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) hkw
  have hdivw : k / m < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hkw
  by_cases hs : k % m = 0
  · have eS : isStart.eval w st = some 1 := by
      simp [isStart, Expr.eval, BinOp.eval, h35, h1, hw1, hs]
    have htl : tl S k = (S.trees (k / m)).map Event.tree := by simp [tl, hs]
    have hToL := hin.toLay k hk hs
    have hA1 : TO + k / m < 2 ^ w := by omega
    have hA2 : TO + k / m + 1 < 2 ^ w := by omega
    have e1 : (Expr.load (.bin .add (.reg 32) batchE)).eval w st = some (M0 (TO + k / m)) := by
      simp [batchE, Expr.eval, BinOp.eval, h32, h35, h1, hdivw, hA1,
        hB.2.2.1 (TO + k / m) (by omega)]
    let st1 : State := { st with regs := Function.update st.regs 36 (M0 (TO + k / m)) }
    have e2 : (Expr.load (.bin .add (.bin .add (.reg 32) batchE) (.const 1))).eval w st1 =
        some (M0 (TO + k / m) + (S.trees (k / m)).length) := by
      simp [st1, batchE, Expr.eval, BinOp.eval, h32, h35, h1, hdivw, hA1, hA2, hw1,
        hB.2.2.1 _ hToL, hin.trLen k hk hs]
    let st2 : State := { st1 with
      regs := Function.update st1.regs 37 (M0 (TO + k / m) + (S.trees (k / m)).length) }
    have hI : TInv R M0 Ev k (M0 (TO + k / m)) (S.trees (k / m)) l (S.trees (k / m)).length
        st2 := by
      refine ⟨le_rfl, by simp [st2, st1], by simp [st2], by simp [st2, st1, h35], ?_⟩
      simp only [Nat.sub_self, List.take_zero, List.map_nil, List.append_nil]
      exact base_upd (base_upd hB (by simp [Scr]) (by decide)) (by simp [Scr]) (by decide)
    have tL := treeLoop_triple (p := p) (ω := ω) (q := q) r21 r33 hw hW
      (by rw [htl, List.length_map] at hq; exact hq)
      (by have := hin.trLay k hk hs; rw [hin.trLen k hk hs] at this; omega)
      (hin.trDat k hk hs) (l0 := l) (k := k)
    have key : Triple w p ω (· = st) (.cond isStart treesPart .nop)
        (fun o st => o = .normal ∧ Base R M0 Ev (l ++ tl S k) st ∧ st.regs 35 = k)
        (34 * (tl S k).length + 28) := by
      refine triple_cost_mono (T_condT (v := 1) eS one_ne_zero
        (T_seq (T_assign e1) (T_seq (T_assign e2)
          (triple_conseq tL (fun s hs' => hs' ▸ hI) (fun o s ⟨ho, hI0⟩ => ⟨ho, ?_, hI0.2.2.2.1⟩)
            le_rfl)))) ?_
      · have := hI0.2.2.2.2
        rwa [Nat.sub_zero, List.take_length, ← htl] at this
      · simp [isStart, batchE, Expr.size, htl]; omega
    exact key st rfl
  · have eS : isStart.eval w st = some 0 := by
      simp [isStart, Expr.eval, BinOp.eval, h35, h1, hmodw, hs]
    have key : Triple w p ω (· = st) (.cond isStart treesPart .nop)
        (fun o st => o = .normal ∧ Base R M0 Ev (l ++ tl S k) st ∧ st.regs 35 = k)
        (34 * (tl S k).length + 28) := by
      refine triple_cost_mono (T_condF eS (T_fin T_nop ⟨rfl, by simpa [tl, hs] using hB, h35⟩))
        (by simp [isStart, Expr.size])
    exact key st rfl

theorem slotRestE_triple (hin : GenInE e S h Ev H TO TL OR M0)
    (hR : GenRegs m Ev h.length H TO TL OR R) (hw : 2 < 2 ^ w) (hW : Ev + 2 * q < 2 ^ w)
    {k : ℕ} (hk : k < h.length) {l : List (Event (Fin m))} (hq : l.length + h[k] ≤ q) :
    Triple w p ω (fun st => Base R M0 Ev l st ∧ st.regs 35 = k)
      (.seq (.assign 38 (.load (.bin .add (.reg 31) (.reg 35))))
        (.seq (.assign 39 (.load (.bin .add (.reg 34) (.bin .mod (.reg 35) (.reg 1)))))
          (.seq copyLoop (.assign 35 (.bin .add (.reg 35) (.const 1))))))
      (fun o st => o = .normal ∧
        Base R M0 Ev (l ++ List.replicate h[k] (.occ (slotEdgeE e k))) st ∧
        st.regs 35 = k + 1)
      (29 * h[k] + 21) := by
  rintro st ⟨hB, h35⟩
  obtain ⟨r1, r21, r30, r31, r32, r33, r34⟩ := hR
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr inferInstance
  have hw1 : 1 < 2 ^ w := by omega
  have h1 : st.regs 1 = m := by rw [hB.1 1 (by simp [Scr])]; exact r1
  have h31 : st.regs 31 = H := by rw [hB.1 31 (by simp [Scr])]; exact r31
  have h34 : st.regs 34 = OR := by rw [hB.1 34 (by simp [Scr])]; exact r34
  have hLay := hin.cntLay
  have hOL := hin.ordLay
  have hkm : k % m < m := Nat.mod_lt _ hm
  have hA1 : H + k < 2 ^ w := by omega
  have hA2 : OR + k % m < 2 ^ w := by omega
  have hmodw : k % m < 2 ^ w := by omega
  have e1 : (Expr.load (.bin .add (.reg 31) (.reg 35))).eval w st = some h[k] := by
    simp [Expr.eval, BinOp.eval, h31, h35, hA1, hB.2.2.1 _ (show H + k < Ev by omega),
      hin.cnt k hk]
  let st1 : State := { st with regs := Function.update st.regs 38 h[k] }
  have e2 : (Expr.load (.bin .add (.reg 34) (.bin .mod (.reg 35) (.reg 1)))).eval w st1 =
      some ((slotEdgeE e k : Fin m) : ℕ) := by
    simp [st1, Expr.eval, BinOp.eval, h34, h35, h1, hmodw, hA2,
      hB.2.2.1 _ (show OR + k % m < Ev by omega), hin.ord _ hkm, slotEdgeE_mod]
  let st2 : State := { st1 with regs := Function.update st1.regs 39 ((slotEdgeE e k : Fin m) : ℕ) }
  have hI : CInv R M0 Ev k h[k] (slotEdgeE e k) l h[k] st2 := by
    refine ⟨le_rfl, by simp [st2, st1], by simp [st2], by simp [st2, st1, h35], ?_⟩
    simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
    exact base_upd (base_upd hB (by simp [Scr]) (by decide)) (by simp [Scr]) (by decide)
  have tC := copyLoop_triple (p := p) (ω := ω) (R := R) (M0 := M0) (k := k)
    (e := slotEdgeE e k) r21 hw hW hq
  have tInc : Triple w p ω (CInv R M0 Ev k h[k] (slotEdgeE e k) l 0)
      (.assign 35 (.bin .add (.reg 35) (.const 1)))
      (fun o st => o = .normal ∧
        Base R M0 Ev (l ++ List.replicate h[k] (.occ (slotEdgeE e k))) st ∧
        st.regs 35 = k + 1) 4 := by
    rintro s ⟨-, -, -, h35', hB'⟩
    have hv : k + 1 < 2 ^ w := by omega
    refine (T_fin (T_assign (r := 35) (v := k + 1) ?_) ⟨rfl, ?_, by simp⟩) s rfl
    · simp [Expr.eval, BinOp.eval, h35', hw1, hv]
    · rw [Nat.sub_zero] at hB'
      exact base_upd hB' (by simp [Scr]) (by decide)
  have key : Triple w p ω (· = st)
      (.seq (.assign 38 (.load (.bin .add (.reg 31) (.reg 35))))
        (.seq (.assign 39 (.load (.bin .add (.reg 34) (.bin .mod (.reg 35) (.reg 1)))))
          (.seq copyLoop (.assign 35 (.bin .add (.reg 35) (.const 1))))))
      (fun o st => o = .normal ∧
        Base R M0 Ev (l ++ List.replicate h[k] (.occ (slotEdgeE e k))) st ∧
        st.regs 35 = k + 1)
      (29 * h[k] + 21) :=
    triple_cost_mono (T_seq (T_assign e1) (T_seq (T_assign e2)
      (triple_seq (triple_conseq tC (fun s hs => hs ▸ hI) (fun _ _ h => h) le_rfl) tInc)))
      (by simp [Expr.size]; omega)
  exact key st rfl

theorem slotBodyE_triple (hin : GenInE e S h Ev H TO TL OR M0)
    (hR : GenRegs m Ev h.length H TO TL OR R) (hw : 2 < 2 ^ w)
    (hW : Ev + 2 * (evsOfE e S h).length < 2 ^ w) {k : ℕ} (hk : k < h.length) :
    Triple w p ω (fun st => Base R M0 Ev (evsOfE e S (h.take k)) st ∧ st.regs 35 = k) slotBody
      (fun o st => o = .normal ∧ Base R M0 Ev (evsOfE e S (h.take (k + 1))) st ∧
        st.regs 35 = k + 1)
      (34 * (slotEventsE e S k h[k]).length + 50) := by
  have hsl := evsOfE_take_succ e S h hk
  rw [slotEventsE_eq] at hsl
  have hle := length_evsOfE_take_le e S h (show k + 1 ≤ h.length by omega)
  rw [hsl] at hle
  simp only [List.length_append, List.length_replicate] at hle
  have t1 := treesCondE_triple (p := p) (ω := ω) hin hR hw hW hk
    (l := evsOfE e S (h.take k)) (by omega)
  have t2 := slotRestE_triple (p := p) (ω := ω) hin hR hw hW hk
    (l := evsOfE e S (h.take k) ++ tl S k) (by simp only [List.length_append]; omega)
  refine triple_cost_mono (triple_seq t1 (triple_conseq t2 (fun _ h => h)
    (fun o st ⟨ho, hB, h35⟩ => ⟨ho, by rw [hsl, ← List.append_assoc]; exact hB, h35⟩) le_rfl))
    ?_
  rw [slotEventsE_eq]; simp only [List.length_append, List.length_replicate]; omega

end Slot

/-! ### The generator in the order `e` -/

section Gen

variable [Nonempty (Fin m)] (e : Fin m ≃ Fin (Fintype.card (Fin m))) (S : Schedule (Fin m))
  (h : List ℕ)

/-- The number of events of slot `k` in the order `e`. -/
def slE (k : ℕ) : ℕ := (slotEventsE e S k (h.getD k 0)).length

variable (R M0 : ℕ → ℕ) (Ev : ℕ)

/-- Main-loop invariant with `r` slots remaining. -/
def MInvE (r : ℕ) (st : State) : Prop :=
  r ≤ h.length ∧ st.regs 35 = h.length - r ∧
    Base R M0 Ev (evsOfE e S (h.take (h.length - r))) st

variable {e S h R M0 Ev} {H TO TL OR : ℕ}

theorem genLoopE_triple (hin : GenInE e S h Ev H TO TL OR M0)
    (hR : GenRegs m Ev h.length H TO TL OR R) (hw : 2 < 2 ^ w)
    (hW : Ev + 2 * (evsOfE e S h).length < 2 ^ w) :
    Triple w p ω (MInvE e S h R M0 Ev h.length) genLoop
      (fun o st => o = .normal ∧ MInvE e S h R M0 Ev 0 st)
      (54 * h.length + 34 * (evsOfE e S h).length + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have r30 : R 30 = h.length := hR.2.2.1
  have hbody : ∀ r, Triple w p ω (MInvE e S h R M0 Ev (r + 1)) slotBody
      (fun o st => o = .normal ∧ MInvE e S h R M0 Ev r st)
      (34 * slE e S h (h.length - (r + 1)) + 50) := by
    intro r st ⟨hr, h35, hB⟩
    have hk : h.length - (r + 1) < h.length := by omega
    have t := slotBodyE_triple (p := p) (ω := ω) hin hR hw hW hk
    refine (triple_conseq t (fun _ h => h)
      (fun o s ⟨ho, hB', h35'⟩ => ⟨ho, by omega, by rw [h35']; omega, by
        rw [show h.length - r = h.length - (r + 1) + 1 by omega]; exact hB'⟩)
      (by simp only [slE]; rw [List.getD_eq_getElem _ _ hk])) st ⟨hB, h35⟩
  have hloop := LCA.triple_loop_var (p := p) (ω := ω) (I := MInvE e S h R M0 Ev)
    (e := .bin .lt (.reg 35) (.reg 30))
    (fun r st ⟨hr, h35, hB⟩ => ⟨1, by
      rw [eval_lt hw1, h35, hB.1 30 (by simp [Scr]), r30]
      simp [show h.length - (r + 1) < h.length by omega], one_ne_zero⟩)
    (fun st ⟨_, h35, hB⟩ => by
      rw [eval_lt hw1, h35, hB.1 30 (by simp [Scr]), r30]; simp)
    hbody h.length
  refine triple_cost_mono hloop ?_
  have hsum : ∑ j ∈ range h.length, (34 * slE e S h (h.length - (j + 1)) + 50 +
      (Expr.bin .lt (.reg 35) (.reg 30)).size + 1) =
      54 * h.length + 34 * (evsOfE e S h).length := by
    rw [sum_congr rfl (fun j _ => show 34 * slE e S h (h.length - (j + 1)) + 50 +
      (Expr.bin .lt (.reg 35) (.reg 30)).size + 1 = 34 * slE e S h (h.length - 1 - j) + 54 by
        simp [Expr.size, show h.length - (j + 1) = h.length - 1 - j by omega])]
    rw [sum_add_distrib, ← mul_sum, sum_range_reflect (fun k => slE e S h k) h.length,
      length_evsOfE]
    simp [slE]; ring
  rw [hsum]; simp [Expr.size]

/-- **The generator writes the `e`-order event list.** The machine program is the unchanged
`genProg`; only its order table differs. -/
theorem genProgE_triple (st0 : State) (hw : 2 < 2 ^ w)
    (hW : Ev + 2 * (evsOfE e S h).length < 2 ^ w)
    (hR : GenRegs m Ev h.length H TO TL OR st0.regs)
    (hin : GenInE e S h Ev H TO TL OR st0.mem) :
    Triple w p ω (· = st0) genProg
      (fun o st => o = .normal ∧ Base st0.regs st0.mem Ev (evsOfE e S h) st)
      (54 * h.length + 34 * (evsOfE e S h).length + 10) := by
  have hw1 : 1 < 2 ^ w := by omega
  have tL := genLoopE_triple (p := p) (ω := ω) hin hR hw hW
  let st1 : State := { st0 with regs := Function.update st0.regs 20 0 }
  let st2 : State := { st1 with regs := Function.update st1.regs 35 0 }
  have hI : MInvE e S h st0.regs st0.mem Ev h.length st2 := by
    refine ⟨le_rfl, by simp [st2], ⟨fun r hr => ?_, ?_, fun x _ => rfl, ?_⟩⟩
    · have h20 : r ≠ 20 := fun e => hr (Or.inl e)
      have h35 : r ≠ 35 := fun e => hr (Or.inr (Or.inl e))
      simp [st2, st1, Function.update_of_ne h20, Function.update_of_ne h35]
    · simp [st2, st1, evsOfE]
    · intro i hi; simp [evsOfE] at hi
  refine triple_cost_mono (T_seq (T_assign (r := 20) (v := 0) (by simp [Expr.eval]))
    (T_seq (T_assign (r := 35) (v := 0) (by simp [Expr.eval]))
      (triple_conseq tL (fun s hs => hs ▸ hI)
        (fun o s ⟨ho, _, _, hB⟩ => ⟨ho, by simpa using hB⟩) le_rfl))) ?_
  simp [Expr.size]; omega

end Gen

/-! ### Generation followed by the event-list program, in the order `e` -/

/-- **Generate (order `e`), initialise, run.** The final memory encodes the `e`-order state, which
is the `σ`-image of the slot model's state on the relabelled graph and schedule. -/
theorem genRunE_triple {n : ℕ} [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m))
    (e : Fin m ≃ Fin (Fintype.card (Fin m))) (S : Schedule (Fin m)) (h : List ℕ)
    {K B A T Ev H TO TL OR : ℕ} (st0 : State)
    (hw : 2 < 2 ^ w) (hL : RunLayout w n m K B A T (evsOfE e S h).length Ev)
    (hreg : st0.regs 0 = n ∧ st0.regs 10 = B ∧ st0.regs 11 = K ∧ st0.regs 12 = A ∧
      st0.regs 13 = T)
    (hR : GenRegs m Ev h.length H TO TL OR st0.regs) (hE : EdgesIn G st0.mem)
    (hin : GenInE e S h Ev H TO TL OR st0.mem) :
    Triple w p ω (· = st0) (.seq genProg (.seq initProg runProg))
      (fun o st => o = .normal ∧ Enc G K B A T
        (relabelSt (sigmaOf e) (stOf (relabelG G (sigmaOf e)) K (relabelS (sigmaOf e) S) h))
        st.mem)
      (54 * h.length + 34 * (evsOfE e S h).length + 10 +
        (m * 12 + K * m * 12 + K * n * 16 + (evsOfE e S h).length * (evCost n K + 26) + 53) +
          1) := by
  obtain ⟨⟨hTm, hTA, hAB, hBw⟩, hmEv, hEvT⟩ := hL
  have hBw' : B < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hBw
  have hW : Ev + 2 * (evsOfE e S h).length < 2 ^ w := by omega
  have t1 := genProgE_triple (p := p) (ω := ω) st0 hw hW hR hin
  refine triple_seq t1 ?_
  intro st hB
  obtain ⟨h0, h10, h11, h12, h13⟩ := hreg
  obtain ⟨r1, r21, -⟩ := hR
  have hreg' : RunRegs n m K B A T (evsOfE e S h).length Ev st.regs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hB.2.1, ?_⟩ <;>
      rw [hB.1 _ (by simp [Scr])] <;> assumption
  have hE' : EdgesIn G st.mem := by
    intro j
    have hj := j.isLt
    rw [hB.2.2.1 _ (by omega), hB.2.2.1 _ (by omega)]
    exact hE j
  have := runAll_triple (p := p) (ω := ω) G (evsOfE e S h) st hw
    ⟨⟨hTm, hTA, hAB, hBw⟩, hmEv, hEvT⟩ hreg' hE' hB.2.2.2
  rw [stOf_eq_run, stateE_eq]
  exact this st rfl

/-! ### The identity order -/

section Identity

variable [Nonempty (Fin m)]

/-- The identity enumeration of `Fin m`. -/
def eId : Fin m ≃ Fin (Fintype.card (Fin m)) := finCongr (Fintype.card_fin m).symm

/-- **In the identity order the slot of index `j` is the edge `j mod m`.** -/
theorem slotEdgeE_eId (j : ℕ) : ((slotEdgeE (eId (m := m)) j : Fin m) : ℕ) = j % m := by
  simp [slotEdgeE, eId, Fintype.card_fin]

/-- **The identity order table.** `GenIn`'s data with the computable table `M (OR + j) = j`. -/
theorem genInE_of_id {S : Schedule (Fin m)} {h : List ℕ} {Ev H TO TL OR : ℕ} {M : ℕ → ℕ}
    (cnt : ∀ k (hk : k < h.length), M (H + k) = h[k]) (cntLay : H + h.length ≤ Ev)
    (ord : ∀ j < m, M (OR + j) = j) (ordLay : OR + m ≤ Ev)
    (toLay : ∀ k < h.length, k % m = 0 → TO + k / m + 1 < Ev)
    (trLen : ∀ k < h.length, k % m = 0 →
      M (TO + k / m + 1) = M (TO + k / m) + (S.trees (k / m)).length)
    (trLay : ∀ k < h.length, k % m = 0 → TL + M (TO + k / m + 1) ≤ Ev)
    (trDat : ∀ k < h.length, k % m = 0 → ∀ t (ht : t < (S.trees (k / m)).length),
      M (TL + (M (TO + k / m) + t)) = ((S.trees (k / m))[t] : ℕ)) :
    GenInE (eId (m := m)) S h Ev H TO TL OR M :=
  ⟨cnt, cntLay, fun j hj => by rw [ord j hj, slotEdgeE_eId, Nat.mod_eq_of_lt hj], ordLay, toLay,
    trLen, trLay, trDat⟩

end Identity

/-! ### Transport of the stopping rule and the selected forest -/

section Transport

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (G : Multigraph V E) (K : ℕ)

/-- Relabelling a graph and an edge set keeps components. -/
lemma comp_relabel (σ : E ≃ E) (F : Finset E) (v : V) :
    comp (relabelG G σ) F v = comp G (F.image σ) v := by
  ext x; simp [comp, joined_relabel]

lemma compCount_relabel (σ : E ≃ E) (F : Finset E) :
    compCount (relabelG G σ) F = compCount G (F.image σ) := by
  unfold compCount comps
  congr 1
  ext c; simp [comp_relabel]

lemma cnt_relabel (σ : E ≃ E) (st : PState E) (i : ℕ) :
    cnt (relabelG G σ) st i = cnt G (relabelSt σ st) i := by
  unfold cnt partEdges
  rw [compCount_relabel]
  simp [relabelSt, image_union]

/-- **The stopping test is invariant under relabelling.** -/
theorem meet_relabel (σ : E ≃ E) (qc : ℝ) (st : PState E) :
    StopMain.Meet (relabelG G σ) K qc st ↔ StopMain.Meet G K qc (relabelSt σ st) := by
  unfold StopMain.Meet
  rw [cnt_relabel]

/-- The `e`-order state at every prefix. -/
theorem stateE_take (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (h : List ℕ) (j : ℕ) :
    runEvents G K PState.empty (evsOfE e S (h.take j)) =
      relabelSt (sigmaOf e) (stOf (relabelG G (sigmaOf e)) K (relabelS (sigmaOf e) S)
        (h.take j)) := by
  rw [stOf_eq_run, stateE_eq]

/-- The first meeting batch of the `e`-order process. -/
def bselE (qc : ℝ) (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (M : ℕ) (h : List ℕ) : ℕ :=
  StopMain.firstB (fun b => StopMain.Meet G K qc
    (runEvents G K PState.empty (evsOfE e S (h.take ((b + 1) * Fintype.card E))))) M

/-- **The `e`-order first meeting batch is the standard one of the relabelled data.** -/
theorem bselE_eq (qc : ℝ) (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (M : ℕ)
    (h : List ℕ) :
    bselE G K qc e S M h =
      StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M h := by
  unfold bselE StopMain.bselS
  have : (fun b => StopMain.Meet G K qc
      (runEvents G K PState.empty (evsOfE e S (h.take ((b + 1) * Fintype.card E))))) =
      (fun b => StopMain.Meet (relabelG G (sigmaOf e)) K qc
        (stOf (relabelG G (sigmaOf e)) K (relabelS (sigmaOf e) S)
          (h.take ((b + 1) * Fintype.card E)))) := by
    funext b
    rw [stateE_take, meet_relabel]
  rw [this]

/-- The `e`-order selected forest at batch `b`, index `i`. -/
def selFE (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (h : List ℕ) (b i : ℕ) : Finset E :=
  Section08.forest G i (evsOfE e S (h.take ((b + 1) * Fintype.card E)))

/-- **The `e`-order selected forest is the `σ`-image of the relabelled selected forest.** -/
theorem selFE_eq (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (h : List ℕ) (b i : ℕ) :
    selFE G e S h b i =
      (selF (relabelG G (sigmaOf e)) (relabelS (sigmaOf e) S) h b i).image (sigmaOf e) := by
  unfold selFE selF
  rw [forestE_eq]

/-- **The selected forest at the `e`-order stopping batch.** -/
theorem selFE_at_bsel (qc : ℝ) (e : E ≃ Fin (Fintype.card E)) (S : Schedule E) (M : ℕ)
    (h : List ℕ) (i : ℕ) :
    selFE G e S h (bselE G K qc e S M h) i =
      (selF (relabelG G (sigmaOf e)) (relabelS (sigmaOf e) S) h
        (StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M h) i).image
        (sigmaOf e) := by
  rw [bselE_eq, selFE_eq]

end Transport

end

end ExactMinCut.Section10.LevelStopE

import Mathlib
import ExactMinCut.Section10.LevelChain2

/-!
# The level table chain, part 3: the whole chain under one layout

`chain` runs the level's whole table chain as one program, under one global memory layout:

1. `frontB`: tree times, gather, sort (as in `LevelChain2.frontA`), then the tie groups
   (`LevelTables3.tieProg`) and the group-end store. The number `k` of tree edges and the number
   `G` of tie groups are data, so the program never takes them as constants. `k` is stored at
   `KA`. `G` is read from memory as `mem (GZ + k)`, where `GZ` is a zero cell placed just before
   the group-id table, which handles `k = 0`. The group-end store `SA + G + 1 := k` uses an address
   computed at run time.
2. `midC`: the merge constant `Tb` (`LevelSchedule.tbProg`, from a real `1` in memory), the merge
   registers, and `LevelTables8.mergeLoop2` (records and grid codes). It then copies the batch-`0`
   count `mem (SA + 1 + g₀)` to a fixed cell `PA`.
3. `tablesK`: `LevelTables5.tablesProg`, except that it reads `k` from memory.
4. `LevelChain.meansStage`: the slot-mean stage.

## Results

* `frontB_run`: sorted array, tree denominators, `k`, `G`, the group starts, and the group-end
  table `cntG` at `SA + h + 1`, with explicit word and real memory frames.
* `wordOnly_frame`: a statement without real stores, flips or calls leaves real memory and the
  stream position unchanged. `run_of_triple` turns a `Triple` into a `Run`.
* `midC_run`, `tablesK_run`, `meansStage_frame` (which is `LevelChain.meansStage_run` plus a
  word-memory frame).
* Mathematics: `pSt_fst_le` (the grid index advances by at most one per step), `exp_le`,
  `encZ_div`, `encZ_lt`, `pinv_filter`, `card_times` (the merge's initial group pointer from the
  number of distinct tree times `≤ t₀`).
* **`chain_run`**: from input data in memory and layout / word-size facts only, the chain halts
  for every bit stream with `LevelStopE3.TabInE eId G (lumpSL idL (gridSet 1 D) Tr τ cap t₀)` on
  the final word memory. It also leaves slot values `y`, `d` at `Y + 2k`, `Y + 2k + 1` with
  `mean (slotBatch k) (slotEdgeE eId k) = y k / d k`, `d > 0` and `y ≥ 0` (via
  `LevelTables7.slotIn_means`). The stream position is unchanged.

## Not done

* The initial group pointer `g₀` of the merge (the number of distinct tree times `≤ t₀`) is an
  input: it is read from memory at `G0A`, with hypothesis
  `g₀ = ((Tr.filter (τ · ≤ t₀)).image τ).card`. Computing it on the machine would need `t₀` in a
  form the machine can compare with tree times; the model has no real multiplication.
* The level constants `z₀`, `D`, `E0`, `K`, `M` are program parameters. The real `1` and
  `dv = 2^{E0}·2D` are inputs in real memory.
* The priorities `R` and the predecessor tree's flags are inputs (`LevelInputs.priProg` is not
  composed here). The registers `16–19` of `SlotIn` are not set.
* No cost bound is stated for `chain`.
-/

namespace ExactMinCut.Section10.LevelChain3

open ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram
open ExactMinCut.Section09.ProcessProgram (setL setRegs)
open ExactMinCut.Section10.LevelChain2
open ExactMinCut.Section10.LevelTables (tauProg tau_run)
open ExactMinCut.Section10.LevelTables2 (sortProg sortProg_sorted rank bef rank_surj rank_inj)
open ExactMinCut.Section10.LevelTables3 (tieProg tie_groups gc bnd InW gc_zero gc_mono gc_le)
open ExactMinCut.Section10.LevelTables6 (cntG ge_table)

noncomputable section

/-! ## The sorted positions -/

/-- The edge (among `0, …, k−1`) of rank `r`. -/
def posR (d : ℕ → ℝ) (k r : ℕ) : ℕ :=
  if h : r < k then Classical.choose (rank_surj (d := d) h) else 0

lemma posR_spec {d : ℕ → ℝ} {k r : ℕ} (hr : r < k) :
    posR d k r < k ∧ rank d k (posR d k r) = r := by
  unfold posR; simp only [hr, ↓reduceDIte]; exact Classical.choose_spec (rank_surj (d := d) hr)

/-- The number of tree edges. -/
abbrev kT (fl : ℕ → ℕ) (m : ℕ) : ℕ := (trs fl m).length

/-- The tree-edge index at sorted position `r`. -/
def posT (fl R : ℕ → ℕ) (c : ℕ → ℝ) (m r : ℕ) : ℕ := posR (dTree fl R c m) (kT fl m) r

/-- The denominator at sorted position `r`. -/
def dsT (fl R : ℕ → ℕ) (c : ℕ → ℝ) (m r : ℕ) : ℝ := dTree fl R c m (posT fl R c m r)

/-- The edge at sorted position `r`. -/
def edT (fl R : ℕ → ℕ) (c : ℕ → ℝ) (m r : ℕ) : ℕ := (trs fl m).getD (posT fl R c m r) 0


/-! ## Frames: real memory and stream position -/

section Frames

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- No real store, no random bit, no call. -/
def WordOnly : Stmt → Prop
  | .rstore _ _ => False
  | .flip _ => False
  | .seq s t => WordOnly s ∧ WordOnly t
  | .cond _ s t => WordOnly s ∧ WordOnly t
  | .loop _ b => WordOnly b
  | .call _ _ _ => False
  | _ => True

/-- **Frame of a word-only statement.** It leaves real memory and the stream position unchanged. -/
theorem wordOnly_frame : ∀ (N : ℕ) (s : Stmt) (st : State) (o : Outcome) (st' : State) (c : ℕ),
    exec w p ω N s st = some (o, st', c) → WordOnly s → st'.rmem = st.rmem ∧ st'.pos = st.pos := by
  intro N
  induction N with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ N ih =>
    intro s st o st' c h hs
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
    | assign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, rfl⟩
    | rassign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, rfl⟩
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, rfl⟩
      · simp at h
    | rstore a e => exact absurd hs (by simp [WordOnly])
    | flip r => exact absurd hs (by simp [WordOnly])
    | seq s t =>
      obtain ⟨hs1, hs2⟩ := hs
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hs1
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          obtain ⟨a1, b1⟩ := ih s st _ _ _ h1 hs1
          obtain ⟨a2, b2⟩ := ih t st1 _ _ _ h2 hs2
          exact ⟨a2.trans a1, b2.trans b1⟩
    | cond e s t =>
      obtain ⟨hs1, hs2⟩ := hs
      rw [exec_cond_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split at h
        · simp at h
        · rename_i o1 st1 c1 h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hs2
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hs1
    | loop e b =>
      have hsb : WordOnly b := hs
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ h1 hsb
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              obtain ⟨a1, b1⟩ := ih b st _ _ _ h1 hsb
              obtain ⟨a2, b2⟩ := ih (.loop e b) st1 _ _ _ h2 hs
              exact ⟨a2.trans a1, b2.trans b1⟩
    | call r f args => exact absurd hs (by simp [WordOnly])
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, rfl⟩

/-- A triple whose postcondition forces a normal outcome gives a run. -/
lemma run_of_triple {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω P s Q B) {st : State} (hP : P st) (hQ : ∀ o x, Q o x → o = .normal) :
    ∃ st' c, Run w p s st ω st' c ∧ Q .normal st' ∧ c ≤ B ∧
      (WordOnly s → st'.rmem = st.rmem ∧ st'.pos = st.pos) := by
  obtain ⟨n, o, st', c, he, hq, hc⟩ := h st hP
  obtain rfl := hQ o st' hq
  exact ⟨st', c, ⟨n, he⟩, hq, hc, fun hs => wordOnly_frame n s st _ st' c he hs⟩

end Frames

/-! ## Front part: tree times, gather, sort, tie groups, group-end table -/

section FrontB

variable {w : ℕ} {p : Program}

/-- Registers of `tieProg` (the count `k`, register `141`, is loaded from memory). -/
def tieRegs (OA TD GA SA : ℕ) : List (ℕ × ℕ) :=
  [(140, 0), (142, OA), (143, TD), (144, GA), (145, SA), (146, 0)]

/-- **The front of the chain.** Word layout from base `B`: identifiers `IA = B`, sorted array
`OA = B + m`, a zero cell `GZ = B + 2m`, group ids `GA = B + 2m + 1`, group starts / group ends
`SA = B + 3m + 1` (cells `SA + 1 … SA + m + 1`), the count `k` at `KA = B + 4m + 3`, the group
count `G` at `GC = B + 4m + 4`. Real layout from base `RB`: denominators by edge `TD = RB`, compacted
denominators `DA = RB + m`. The counts `k` and `G` are data: they are kept in memory and read back,
never baked into the program. -/
def frontB (m FB CB PB B RB : ℕ) : Stmt :=
  .seq (setL (tauRegs m FB CB PB RB)) <|
  .seq tauProg <|
  .seq (setL (gatherRegs m FB RB B (RB + m))) <|
  .seq gatherProg <|
  .seq (.store (.const (B + 4 * m + 3)) (.reg 116)) <|
  .seq (setL (sortRegs (RB + m) B (B + m))) <|
  .seq (.assign 91 (.reg 116)) <|
  .seq sortProg <|
  .seq (setL (tieRegs (B + m) RB (B + 2 * m + 1) (B + 3 * m + 1))) <|
  .seq (.assign 141 (.load (.const (B + 4 * m + 3)))) <|
  .seq tieProg <|
  .seq (.store (.const (B + 2 * m)) (.const 0)) <|
  .seq (.store (.const (B + 4 * m + 4))
    (.load (.bin .add (.const (B + 2 * m)) (.load (.const (B + 4 * m + 3)))))) <|
  .store (.bin .add (.const (B + 3 * m + 2)) (.load (.const (B + 4 * m + 4))))
    (.load (.const (B + 4 * m + 3)))

/-- **The front of the chain, run.** From the tree flags `fl` (at `FB + f`), priorities `R` (at
`PB + f`) and positive tree capacities `c` (real, at `CB + f`), for every bit stream `frontB` halts
with: the sorted array (`edT r` at `B + m + r`, the tree edge of rank `r`), the denominators
`2^{R_f} c_f` of the tree edges at real `RB + f`, `k` at `B + 4m + 3`, the group count
`G = gc dsT k` at `B + 4m + 4`, the group starts (`LevelTables3.tie_groups`) and the group-end
table `cntG h` at `SA + h + 1` for `h ≤ G` (`LevelTables6.ge_table`); word memory outside
`[B, B + 4m + 5)`, real memory outside `[RB, RB + 2m)` and the stream position unchanged. -/
theorem frontB_run (hw : 2 ≤ w) {ω : ℕ → Bool} {m FB CB PB B RB Rmax : ℕ}
    {fl R : ℕ → ℕ} {c : ℕ → ℝ} (st : State)
    (hRm : Rmax < 2 ^ w) (hR : ∀ f, R f ≤ Rmax)
    (hFB : FB + m ≤ B) (hPB : PB + m ≤ B) (hCB : CB + m ≤ RB)
    (hBw : B + 4 * m + 5 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hin : ∀ f, f < m → st.mem (FB + f) = fl f ∧ st.mem (PB + f) = R f ∧
      st.rmem (CB + f) = c f)
    (hc : ∀ f, f < m → fl f ≠ 0 → 0 < c f) :
    ∃ st' cst, Run w p (frontB m FB CB PB B RB) st ω st' cst ∧
      (∀ r, r < kT fl m → st'.mem (B + m + r) = edT fl R c m r) ∧
      (∀ f, f < m → fl f ≠ 0 → st'.rmem (RB + f) = 2 ^ R f * c f) ∧
      st'.mem (B + 4 * m + 3) = kT fl m ∧
      st'.mem (B + 4 * m + 4) = gc (dsT fl R c m) (kT fl m) ∧
      (∀ i, i < kT fl m → bnd (dsT fl R c m) i →
        st'.mem (B + 3 * m + 1 + gc (dsT fl R c m) (i + 1)) = i) ∧
      (∀ h, h ≤ gc (dsT fl R c m) (kT fl m) →
        st'.mem (B + 3 * m + 1 + h + 1) = cntG (dsT fl R c m) (kT fl m) h) ∧
      (∀ a, (a < B ∨ B + 4 * m + 5 ≤ a) → st'.mem a = st.mem a) ∧
      (∀ a, (a < RB ∨ RB + 2 * m ≤ a) → st'.rmem a = st.rmem a) ∧
      st'.pos = st.pos := by
  have hw1 : 1 ≤ w := by omega
  have h1 := pow_pos_one hw1
  have hk : kT fl m ≤ m := length_trs_le fl m
  set k := kT fl m with hkdef
  set ds := dsT fl R c m with hdsdef
  -- 1. tau registers
  have q1 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (tauRegs m FB CB PB RB) st (by
      intro x hx; simp only [tauRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s1 : State := { st with regs := setRegs st.regs (tauRegs m FB CB PB RB) } with hs1
  -- 2. tau
  obtain ⟨s2, c2, q2, hTDout, hTDfr, hm2, hp2, -⟩ :=
    tau_run (p := p) (ω := ω) (m := m) (FB := FB) (CB := CB) (PB := PB) (TD := RB) (fl := fl) (R := R) (c := c) hw1 hRm hR (by omega) (by omega)
      (by omega) (by omega) (fun f f' hf hf' => by omega) m 0 s1
      (by omega) (by simp [s1, tauRegs, setRegs]) (by simp [s1, tauRegs, setRegs])
      (by simp [s1, tauRegs, setRegs]) (by simp [s1, tauRegs, setRegs])
      (by simp [s1, tauRegs, setRegs]) (by simp [s1, tauRegs, setRegs])
      (fun f _ hf => by simpa [s1] using hin f hf)
  set dd : ℕ → ℝ := fun f => if fl f = 0 then s1.rmem (RB + f) else 2 ^ R f * c f with hdd
  -- 3. gather registers
  have q3 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (gatherRegs m FB RB B (RB + m)) s2 (by
      intro x hx; simp only [gatherRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s3 : State := { s2 with regs := setRegs s2.regs (gatherRegs m FB RB B (RB + m)) } with hs3
  -- 4. gather
  obtain ⟨s4, c4, q4, h116, hidx, hrmD, hsorted, hmemb, hm4, hrm4, -, hp4, -⟩ :=
    gather_sortInput (p := p) (ω := ω) (m := m) (TF := FB) (TD := RB) (IA := B) (DA := RB + m) (fl := fl) (dd := dd) hw1 (by omega) (by omega) (by omega)
      (by omega) (fun x f hx hf => by omega) (fun x f hx hf => by omega) s3
      (by simp [s3, gatherRegs, setRegs]) (by simp [s3, gatherRegs, setRegs])
      (by simp [s3, gatherRegs, setRegs]) (by simp [s3, gatherRegs, setRegs])
      (by simp [s3, gatherRegs, setRegs]) (by simp [s3, gatherRegs, setRegs])
      (by simp [s3, gatherRegs, setRegs])
      (fun f hf => by simp only [s3]; rw [hm2]; simpa [s1] using (hin f hf).1)
      (fun f hf => by simp only [s3]; rw [hTDout f (Nat.zero_le _) hf])
  have h116k : s4.regs 116 = k := h116
  have hdx : ∀ x, x < k → s4.rmem (RB + m + x) = dTree fl R c m x := by
    intro x hx
    rw [hrmD x hx]
    have hmem : (trs fl m).getD x 0 ∈ trs fl m := by
      rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
    have hne : fl ((trs fl m).getD x 0) ≠ 0 := (mem_trs.1 hmem).2
    simp only [hdd, dTree, hne, ↓reduceIte]
  have hTDf : ∀ f, f < m → fl f ≠ 0 → s4.rmem (RB + f) = 2 ^ R f * c f := by
    intro f hf hne
    rw [hrm4 _ (fun x hx => by omega)]; simp only [s3]
    rw [hTDout f (Nat.zero_le _) hf]; simp [hne]
  -- 5. store `k`
  have eKA : B + 4 * m + 3 < 2 ^ w := by omega
  have q5 := Run.store (w := w) (p := p) (ω := ω) (st := s4) (a := .const (B + 4 * m + 3))
    (e := .reg 116) (x := B + 4 * m + 3) (v := k) (by simp [Expr.eval, eKA])
    (by simp [Expr.eval, h116k])
  set s5 : State := { s4 with mem := Function.update s4.mem (B + 4 * m + 3) k,
                                touched := s4.touch (B + 4 * m + 3) } with hs5
  -- 6. sort registers
  have q6 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (sortRegs (RB + m) B (B + m)) s5 (by
      intro x hx; simp only [sortRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s6 : State := { s5 with regs := setRegs s5.regs (sortRegs (RB + m) B (B + m)) } with hs6
  have h116' : s6.regs 116 = k := by
    simp [s6, s5, sortRegs, setRegs, Function.update_of_ne, h116k]
  -- 7. k := r116
  set s7 : State := { s6 with regs := Function.update s6.regs 91 k } with hs7
  have q7 : Run w p (.assign 91 (.reg 116)) s6 ω s7 2 := by
    have := Run.assign (w := w) (p := p) (r := 91) (ω := ω) (st := s6) (e := .reg 116)
      (v := k) (by simp [Expr.eval, h116'])
    simpa [Expr.size] using this
  -- 8. sort
  obtain ⟨s8, c8, q8, hsort, -, hmfr, hrm8, hp8, -⟩ :=
    sortProg_sorted (p := p) (ω := ω) (d := dTree fl R c m) (idf := fun x => (trs fl m).getD x 0)
      (k := k) (DA := RB + m) (IA := B) (OA := B + m) hw (by omega) (by omega) (by omega)
      (by omega) (fun x r hx hr => by omega) s7
      (by simp [s7, s6, sortRegs, setRegs]) (by simp [s7])
      (by simp [s7, s6, sortRegs, setRegs]) (by simp [s7, s6, sortRegs, setRegs])
      (by simp [s7, s6, sortRegs, setRegs])
      (fun x hx => by simp only [s7, s6, s5]; exact hdx x hx)
      (fun x hx => by
        simp only [s7, s6, s5]
        rw [Function.update_of_ne (by omega)]; exact hidx x hx)
  have hOA8 : ∀ r, r < k → s8.mem (B + m + r) = edT fl R c m r := by
    intro r hr
    obtain ⟨x, hx, hrank, hmem⟩ := hsort r hr
    have hsp := posR_spec (d := dTree fl R c m) hr
    have hxe : x = posT fl R c m r := rank_inj hx hsp.1 (hrank.trans hsp.2.symm)
    rw [hmem, hxe]; rfl
  have hpos_lt : ∀ r, r < k → posT fl R c m r < k := fun r hr =>
    (posR_spec (d := dTree fl R c m) hr).1
  have hed_lt : ∀ r, r < k → edT fl R c m r < m := fun r hr => getD_trs_lt (hpos_lt r hr)
  have hed_tr : ∀ r, r < k → fl (edT fl R c m r) ≠ 0 := by
    intro r hr
    have hx := hpos_lt r hr
    have hmem : (trs fl m).getD (posT fl R c m r) 0 ∈ trs fl m := by
      rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
    exact (mem_trs.1 hmem).2
  have hds_eq : ∀ r, r < k → 2 ^ R (edT fl R c m r) * c (edT fl R c m r) = ds r := by
    intro r _; rfl
  have hKA8 : s8.mem (B + 4 * m + 3) = k := by
    rw [hmfr _ (fun r hr => by omega)]; simp [s7, s6, s5]
  have hrm8' : s8.rmem = s4.rmem := by rw [hrm8]
  -- 9. tie registers
  have q9 := LevelChain.setL_run (w := w) (p := p) (ω := ω)
    (tieRegs (B + m) RB (B + 2 * m + 1) (B + 3 * m + 1)) s8 (by
      intro x hx; simp only [tieRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s9 : State := { s8 with regs := setRegs s8.regs (tieRegs (B + m) RB (B + 2 * m + 1) (B + 3 * m + 1)) } with hs9
  -- 10. k into register 141
  set s10 : State := { s9 with regs := Function.update s9.regs 141 k } with hs10
  have q10 : Run w p (.assign 141 (.load (.const (B + 4 * m + 3)))) s9 ω s10 3 := by
    have := Run.assign (w := w) (p := p) (r := 141) (ω := ω) (st := s9)
      (e := .load (.const (B + 4 * m + 3))) (v := k)
      (by simp [Expr.eval, eKA, s9, hKA8])
    simpa [Expr.size] using this
  -- 11. tie groups
  obtain ⟨s11, c11, q11, hGA, hSt, hfr11, hrm11, hp11, -⟩ :=
    tie_groups (p := p) (ω := ω) (ds := ds) (k := k) (OA := B + m) (TD := RB)
      (GA := B + 2 * m + 1) (SA := B + 3 * m + 1) hw (by omega) (by omega) (by omega) s10
      (by simp [s10, s9, tieRegs, setRegs]) (by simp [s10])
      (by simp [s10, s9, tieRegs, setRegs]) (by simp [s10, s9, tieRegs, setRegs])
      (by simp [s10, s9, tieRegs, setRegs]) (by simp [s10, s9, tieRegs, setRegs])
      (by simp [s10, s9, tieRegs, setRegs])
      (fun r hr => by
        simp only [s10, s9]; rw [hOA8 r hr]; have := hed_lt r hr; omega)
      (fun r hr => by
        simp only [s10, s9]; rw [hOA8 r hr, hrm8', hTDf _ (hed_lt r hr) (hed_tr r hr)]; exact hds_eq r hr)
  have hKA11 : s11.mem (B + 4 * m + 3) = k := by
    rw [hfr11 _ (by simp only [InW]; omega)]; simp only [s10, s9]; exact hKA8
  have hOA11 : ∀ r, r < k → s11.mem (B + m + r) = edT fl R c m r := by
    intro r hr
    rw [hfr11 _ (by simp only [InW]; omega)]; simp only [s10, s9]; exact hOA8 r hr
  -- 12. the zero cell
  have eGZ : B + 2 * m < 2 ^ w := by omega
  have q12 := Run.store (w := w) (p := p) (ω := ω) (st := s11) (a := .const (B + 2 * m))
    (e := .const 0) (x := B + 2 * m) (v := 0) (by simp [Expr.eval, eGZ])
    (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
  set s12 : State := { s11 with mem := Function.update s11.mem (B + 2 * m) 0,
                                touched := s11.touch (B + 2 * m) } with hs12
  -- 13. the group count `G`
  set G := gc ds k with hG
  have hGk : G ≤ k := gc_le k
  have hGv : s12.mem (B + 2 * m + k) = G := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; simp [s12, hG, h0, gc_zero]
    · have e : B + 2 * m + k = B + 2 * m + 1 + (k - 1) := by omega
      simp only [s12]
      rw [Function.update_of_ne (by omega), e, hGA (k - 1) (by omega),
        show k - 1 + 1 = k by omega]
  have eGC : B + 4 * m + 4 < 2 ^ w := by omega
  have q13 := Run.store (w := w) (p := p) (ω := ω) (st := s12) (a := .const (B + 4 * m + 4))
    (e := .load (.bin .add (.const (B + 2 * m)) (.load (.const (B + 4 * m + 3)))))
    (x := B + 4 * m + 4) (v := G) (by simp [Expr.eval, eGC])
    (by
      have hk12 : s12.mem (B + 4 * m + 3) = k := by
        simp only [s12]; rw [Function.update_of_ne (by omega)]; exact hKA11
      simp [Expr.eval, BinOp.eval, eKA, eGZ, hk12, show B + 2 * m + k < 2 ^ w by omega, hGv])
  set s13 : State := { s12 with mem := Function.update s12.mem (B + 4 * m + 4) G,
                                touched := s12.touch (B + 4 * m + 4) } with hs13
  -- 14. the group-end store `SA + G + 1 := k`
  have hk13 : s13.mem (B + 4 * m + 3) = k := by
    simp only [s13, s12]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hKA11
  have hG13 : s13.mem (B + 4 * m + 4) = G := by simp [s13]
  have q14 := Run.store (w := w) (p := p) (ω := ω) (st := s13)
    (a := .bin .add (.const (B + 3 * m + 2)) (.load (.const (B + 4 * m + 4))))
    (e := .load (.const (B + 4 * m + 3))) (x := B + 3 * m + 2 + G) (v := k)
    (by simp [Expr.eval, BinOp.eval, eGC, hG13, show B + 3 * m + 2 < 2 ^ w by omega,
          show B + 3 * m + 2 + G < 2 ^ w by omega])
    (by simp [Expr.eval, eKA, hk13])
  set s14 : State := { s13 with mem := Function.update s13.mem (B + 3 * m + 2 + G) k,
                                touched := s13.touch (B + 3 * m + 2 + G) } with hs14
  -- the final memory, region by region
  have m14 : ∀ a, a ≠ B + 3 * m + 2 + G → a ≠ B + 4 * m + 4 → a ≠ B + 2 * m →
      s14.mem a = s11.mem a := by
    intro a h1 h2 h3
    simp only [s14, s13, s12]
    rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  have hrm14 : s14.rmem = s4.rmem := by
    simp only [s14, s13, s12]; rw [hrm11]; simp only [s10, s9]; exact hrm8'
  have hOA14 : ∀ r, r < k → s14.mem (B + m + r) = edT fl R c m r := fun r hr => by
    rw [m14 _ (by omega) (by omega) (by omega)]; exact hOA11 r hr
  have hTD14 : ∀ f, f < m → fl f ≠ 0 → s14.rmem (RB + f) = 2 ^ R f * c f := fun f hf hne => by
    rw [hrm14]; exact hTDf f hf hne
  have hSt14 : ∀ i, i < k → bnd ds i → s14.mem (B + 3 * m + 1 + gc ds (i + 1)) = i := by
    intro i hi hb
    have := gc_mono (ds := ds) (show i + 1 ≤ k by omega)
    rw [m14 _ (by omega) (by omega) (by omega)]; exact hSt i hi hb
  have hge : ∀ h, h ≤ G → s14.mem (B + 3 * m + 1 + h + 1) = cntG ds k h := by
    have tt := LevelSchedule.tie_tables (ds := ds) (k := k) (OA := B + m) (TD := RB)
      (SA := B + 3 * m + 1) (K := 0) (mem := s14.mem) (rmem := s14.rmem) hSt14
      (fun r hr => by rw [hOA14 r hr, hTD14 _ (hed_lt r hr) (hed_tr r hr)]; exact hds_eq r hr)
      (fun r hr => by
        rw [← hds_eq r hr]
        have := hc _ (hed_lt r hr) (hed_tr r hr)
        positivity)
    obtain ⟨-, -, -, hps, -⟩ := tt
    exact ge_table (ds := ds) (k := k) (M := s14.mem) (SA := B + 3 * m + 1) hps
      (by simp only [s14]; rw [show B + 3 * m + 1 + gc ds k + 1 = B + 3 * m + 2 + G by omega];
          simp)
  refine ⟨s14, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq (q9.seq
    (q10.seq (q11.seq (q12.seq (q13.seq q14)))))))))))), hOA14, hTD14, ?_, ?_, hSt14, hge,
    fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rw [m14 _ (by omega) (by omega) (by omega)]; exact hKA11
  · simp only [s14]; rw [Function.update_of_ne (by omega)]; exact hG13
  · rw [m14 _ (by omega) (by omega) (by omega), hfr11 _ (by simp only [InW]; omega)]
    simp only [s10, s9]
    rw [hmfr _ (fun r hr => by omega)]
    simp only [s7, s6, s5]
    rw [Function.update_of_ne (by omega), hm4 _ (fun x hx => by omega)]
    simp only [s3]; rw [hm2]
  · rw [hrm14, hrm4 _ (fun x hx => by omega)]
    simp only [s3]
    rw [hTDfr _ (fun f _ hf => by omega)]
  · simp only [s14, s13, s12]; rw [hp11]; simp only [s10, s9]; rw [hp8]
    simp only [s7, s6, s5]; rw [hp4]; simp only [s3]; rw [hp2]

end FrontB

/-! ## Middle part: the constant `Tb`, the merge with grid codes, the batch-0 count -/

section Mid

variable {w : ℕ} {p : Program}

open ExactMinCut.Section10.LevelMerge (pSt PInv)
open ExactMinCut.Section10.LevelMerge2 (Hyp Inv Tb recK recP encZ inv_zero)

/-- Registers of the merge loop (the group pointer `160` and the group count `162` are loaded from
memory). -/
def mergeRegs (D E0 M SA OA TD BR : ℕ) (z₀ : ℤ) : List (ℕ × ℕ) :=
  [(152, (z₀ % (D : ℤ)).toNat), (153, D), (154, ((E0 : ℤ) + z₀ / (D : ℤ)).toNat), (161, 0),
    (163, M), (170, SA), (171, OA), (172, TD), (173, BR)]

/-- **The middle of the chain.** The real `1` from `ONE` into real register `11`; `Tb` into real
register `22` (`LevelSchedule.tbProg`); the merge registers, the initial group pointer `g₀` from
`G0A` and the group count `G` from `GC`; the merge loop with the grid-code table
(`LevelTables8.mergeLoop2`); finally the batch-`0` count `mem (SA + 1 + g₀)` copied to `PA`. -/
def midC (D E0 K M SA OA TD BR GC G0A ONE PA : ℕ) (z₀ : ℤ) : Stmt :=
  .seq (.rassign 11 (.load (.const ONE))) <|
  .seq (LevelSchedule.tbProg (1024 * K * (2 * D)) E0) <|
  .seq (setL (mergeRegs D E0 M SA OA TD BR z₀)) <|
  .seq (.assign 160 (.load (.const G0A))) <|
  .seq (.assign 162 (.load (.const GC))) <|
  .seq LevelTables8.mergeLoop2 <|
  .store (.const PA) (.load (.bin .add (.const (SA + 1)) (.load (.const G0A))))

/-- **The middle of the chain, run.** Under the merge hypotheses `Hyp` on the starting memory, with
`G` at `GC`, `g₀` at `G0A` and the real `1` at `ONE`, `midC` halts with the merge records at
`BR + 2j`, `BR + 2j + 1` (`j < M`), the grid codes at `BR + 2M + j` (`j ≤ M`), and
`mem PA = mem₀ (SA + 1 + g₀)`; word memory outside `[BR, BR + 3M]` and `PA`, real memory and the
stream position unchanged. -/
theorem midC_run {ω : ℕ → Bool} {D E0 K G M SA OA TD BR Smax GC G0A ONE PA : ℕ} {L : List ℝ}
    {z₀ : ℤ} {g₀ : ℕ} {posf ef : ℕ → ℕ} {dg : ℕ → ℝ} (st : State)
    (H : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg st.mem st.rmem)
    (hGC : st.mem GC = G) (hG0 : st.mem G0A = g₀) (hONE : st.rmem ONE = 1)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0 : E0 < 2 ^ w) (hZw : BR + 3 * M + 1 < 2 ^ w)
    (hOAw : OA < 2 ^ w) (hTDw : TD < 2 ^ w)
    (hGCB : GC < BR) (hG0B : G0A < BR) (hONEw : ONE < 2 ^ w) (hSAg : SA + G + 1 < BR)
    (hPA : PA < BR ∨ BR + 3 * M + 1 ≤ PA) (hPAw : PA < 2 ^ w) :
    ∃ st' c, Run w p (midC D E0 K M SA OA TD BR GC G0A ONE PA z₀) st ω st' c ∧
      (∀ j, j < M → st'.mem (BR + 2 * j) = recK D L (pSt 1 D L z₀ g₀ j) ∧
        st'.mem (BR + 2 * j + 1) = recP D E0 L (pSt 1 D L z₀ g₀ j)) ∧
      (∀ j, j ≤ M → st'.mem (BR + 2 * M + j) = encZ D E0 (pSt 1 D L z₀ g₀ j).1) ∧
      st'.mem PA = st.mem (SA + 1 + g₀) ∧
      (∀ a, (a < BR ∨ BR + 3 * M + 1 ≤ a) → a ≠ PA → st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos := by
  have hw := H.hw
  have hD := H.hD
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hSAB := H.hSAB
  have hg₀G := H.hg₀
  -- 1. the real one
  have q1 := Run.rassign (w := w) (p := p) (ω := ω) (st := st) (r := 11)
    (e := .load (.const ONE)) (v := 1) (by simp [RExpr.eval, Expr.eval, hONEw, hONE])
  set s1 : State := { st with rregs := Function.update st.rregs 11 1 } with hs1
  -- 2. `Tb`
  obtain ⟨s2, c2, q2, h22, hp2, hm2, hrm2, -⟩ :=
    LevelSchedule.tb_run_Tb (p := p) (ω := ω) (D := D) (E0 := E0) (K := K) hw hN hE0 s1
      (by simp [s1])
  -- 3. merge registers
  have h00 : (z₀ % (D : ℤ)).toNat < D := by
    have := Int.emod_lt_of_pos z₀ (show (0 : ℤ) < D by omega)
    have := Int.emod_nonneg z₀ (show (D : ℤ) ≠ 0 by omega)
    omega
  have hs0 := H.hs 0 (Nat.zero_le _)
  simp only [LevelMerge.pSt] at hs0
  have hsw : ((E0 : ℤ) + z₀ / (D : ℤ)).toNat < 2 ^ w := by
    have : ((E0 : ℤ) + z₀ / (D : ℤ)).toNat ≤ D * (((E0 : ℤ) + z₀ / (D : ℤ)).toNat + 1) := by
      nlinarith
    omega
  have q3 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (mergeRegs D E0 M SA OA TD BR z₀) s2
    (by
      intro x hx; simp only [mergeRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
        first | exact hsw | omega)
  set s3 : State := { s2 with regs := setRegs s2.regs (mergeRegs D E0 M SA OA TD BR z₀) }
    with hs3
  -- 4. `g₀`, `G`
  have hm3 : s3.mem = st.mem := by simp only [s3]; rw [hm2]
  set s4 : State := { s3 with regs := Function.update s3.regs 160 g₀ } with hs4
  have q4 : Run w p (.assign 160 (.load (.const G0A))) s3 ω s4 3 := by
    have := Run.assign (w := w) (p := p) (r := 160) (ω := ω) (st := s3)
      (e := .load (.const G0A)) (v := g₀)
      (by simp [Expr.eval, show G0A < 2 ^ w by omega, hm3, hG0])
    simpa [Expr.size] using this
  set s5 : State := { s4 with regs := Function.update s4.regs 162 G } with hs5
  have q5 : Run w p (.assign 162 (.load (.const GC))) s4 ω s5 3 := by
    have := Run.assign (w := w) (p := p) (r := 162) (ω := ω) (st := s4)
      (e := .load (.const GC)) (v := G)
      (by simp [Expr.eval, show GC < 2 ^ w by omega, s4, hm3, hGC])
    simpa [Expr.size] using this
  have hm5 : s5.mem = st.mem := by simp only [s5, s4]; exact hm3
  have hrm5 : s5.rmem = st.rmem := by simp only [s5, s4, s3]; rw [hrm2]
  -- 5. the merge loop
  have hI : Inv D E0 K G M SA OA TD BR L z₀ g₀ s5.mem s5.rmem s5.pos 0 s5 :=
    inv_zero s5 (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5, s4]) (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5]) (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5, s4, s3, setRegs, mergeRegs]) (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5, s4, s3, setRegs, mergeRegs]) (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp only [s5, s4, s3]; exact h22)
  have H' : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg s5.mem s5.rmem := by
    rw [hm5, hrm5]; exact H
  obtain ⟨s6, c6, q6, hrec, hcode, hfr6, hrm6, hp6, -⟩ :=
    LevelTables8.merge2_run (p := p) (ω := ω) H' hI hZw
  -- 6. the batch-0 count
  have hg6 : s6.mem G0A = g₀ := by rw [hfr6 _ (Or.inl hG0B), hm5, hG0]
  have hP6 : s6.mem (SA + 1 + g₀) = st.mem (SA + 1 + g₀) := by
    rw [hfr6 _ (Or.inl (by omega)), hm5]
  have q7 := Run.store (w := w) (p := p) (ω := ω) (st := s6) (a := .const PA)
    (e := .load (.bin .add (.const (SA + 1)) (.load (.const G0A)))) (x := PA)
    (v := st.mem (SA + 1 + g₀)) (by simp [Expr.eval, hPAw])
    (by simp [Expr.eval, BinOp.eval, show G0A < 2 ^ w by omega, hg6,
          show SA + 1 < 2 ^ w by omega, show SA + 1 + g₀ < 2 ^ w by omega, hP6])
  refine ⟨_, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7))))), fun j hj => ?_,
    fun j hj => ?_, by simp, fun a ha hne => ?_, ?_, ?_⟩
  · have hne1 : BR + 2 * j ≠ PA := by omega
    have hne2 : BR + 2 * j + 1 ≠ PA := by omega
    simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]; exact hrec j hj
  · have hne : BR + 2 * M + j ≠ PA := by omega
    simp only [Function.update_of_ne hne]; exact hcode j hj
  · simp only [Function.update_of_ne hne]; rw [hfr6 a ha, hm5]
  · show s6.rmem = st.rmem
    rw [hrm6, hrm5]
  · show s6.pos = st.pos
    rw [hp6]; simp only [s5, s4, s3]; rw [hp2]
end Mid

/-! ## The tree tables with the count `k` read from memory -/

section TablesK

variable {w : ℕ} {p : Program}

open ExactMinCut.Section10.LevelTables5 (toProg to_run cf)

/-- `LevelTables5.tablesProg` with the number `k` of tree edges loaded from `KA` instead of being a
program constant. -/
def tablesK (KA OA TL NR BR GE TO PA : ℕ) : Stmt :=
  .seq (.assign 96 (.load (.const KA))) (.seq (.assign 97 (.const OA)) (.seq (.assign 98 (.const TL))
    (.seq DepthProgram.copyProg (toProg NR BR GE TO PA))))

lemma wordOnly_copy : WordOnly DepthProgram.copyProg := by
  simp [WordOnly, DepthProgram.copyProg, DepthProgram.copyBody]

lemma wordOnly_to (NR BR GE TO PA : ℕ) : WordOnly (toProg NR BR GE TO PA) := by
  simp [WordOnly, toProg, LevelTables5.toBody]

/-- **The tree tables, run.** As `LevelTables5.tables_run`, with `k` read at `KA`; in addition real
memory and the stream position are unchanged. -/
theorem tablesK_run {ω : ℕ → Bool} {k KA OA TL NR BR GE TO PA : ℕ} {kind pay ge : ℕ → ℕ}
    (hw : 1 ≤ w) (st : State) (hKA : st.mem KA = k) (hKAw : KA < 2 ^ w)
    (hT : TO + NR + 2 < 2 ^ w) (hOA : OA + k ≤ TL) (hTL : TL + k ≤ TO)
    (hBR : BR + 2 * NR ≤ TL) (hPA : PA < TL) (hGE : GE < TL)
    (hk : ∀ j, j < NR → st.mem (BR + 2 * j) = kind j)
    (hp : ∀ j, j < NR → st.mem (BR + 2 * j + 1) = pay j)
    (hg : ∀ j, j < NR → kind j ≠ 0 → GE + pay j < TL ∧ st.mem (GE + pay j) = ge (pay j)) :
    ∃ st' c, Run w p (tablesK KA OA TL NR BR GE TO PA) st ω st' c ∧
      (∀ r, r < k → st'.mem (TL + r) = st.mem (OA + r)) ∧ st'.mem TO = 0 ∧
      (∀ b, b ≤ NR → st'.mem (TO + (b + 1)) = cf (st.mem PA) kind pay ge b) ∧
      (∀ a, a < TL → st'.mem a = st.mem a) ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos := by
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  set s1 : State := { st with regs := Function.update st.regs 96 k } with hs1
  have q1 : Run w p (.assign 96 (.load (.const KA))) st ω s1 3 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 96) (ω := ω) (st := st)
      (e := .load (.const KA)) (v := k) (by simp [Expr.eval, hKAw, hKA])
  set s2 : State := { s1 with regs := Function.update s1.regs 97 OA } with hs2
  have q2 : Run w p (.assign 97 (.const OA)) s1 ω s2 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 97) (ω := ω) (st := s1)
      (e := .const OA) (v := OA) (by simp [Expr.eval]; omega)
  set s3 : State := { s2 with regs := Function.update s2.regs 98 TL } with hs3
  have q3 : Run w p (.assign 98 (.const TL)) s2 ω s3 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 98) (ω := ω) (st := s2)
      (e := .const TL) (v := TL) (by simp [Expr.eval]; omega)
  obtain ⟨s4, c4, q4, ⟨-, hcp, hfr4⟩, -, hf4⟩ :=
    run_of_triple (DepthProgram.copyProg_triple (w := w) (p := p) (ω := ω) (M0 := st.mem)
      (Q := OA) (D := TL) (N := k) hw1 (Or.inl hOA) (by omega) (by omega))
      (st := s3) ⟨by simp [s3, s2, s1], by simp [s3, s2, s1], by simp [s3], by simp [s3, s2, s1]⟩
      (fun o x hx => hx.1)
  obtain ⟨hrm4, hp4⟩ := hf4 wordOnly_copy
  have hbel : ∀ a, a < TL → s4.mem a = st.mem a := fun a ha => hfr4 a (Or.inl ha)
  obtain ⟨s5, c5, q5, ⟨-, h0, hb, hout⟩, -, hf5⟩ :=
    run_of_triple (to_run (w := w) (p := p) (ω := ω) (M0 := s4.mem) (PA := PA) (NR := NR)
      (BR := BR) (GE := GE) (TO := TO) (kind := kind) (pay := pay) (ge := ge)
      hw1 hT (by omega) (by omega) (by omega)
      (fun j hj => by rw [hbel _ (by omega)]; exact hk j hj)
      (fun j hj => by rw [hbel _ (by omega)]; exact hp j hj)
      (fun j hj hk0 => by
        obtain ⟨h1, h2⟩ := hg j hj hk0
        exact ⟨by omega, by rw [hbel _ h1]; exact h2⟩)) (st := s4) rfl (fun o x hx => hx.1)
  obtain ⟨hrm5, hp5⟩ := hf5 (wordOnly_to _ _ _ _ _)
  refine ⟨s5, _, q1.seq (q2.seq (q3.seq (q4.seq q5))), fun r hr => ?_, h0, fun b hb' => ?_,
    fun a ha => ?_, ?_, ?_⟩
  · rw [hout _ (Or.inl (by omega))]; exact hcp r hr
  · rw [hb b hb', hbel PA hPA]
  · rw [hout _ (Or.inl (by omega))]; exact hbel a ha
  · rw [hrm5, hrm4]
  · rw [hp5, hp4]

end TablesK

/-! ## The slot-mean stage with its word-memory frame -/

section MeansFrame

variable {w : ℕ} {p : Program}

open ExactMinCut.Section10.LevelChain (meansStage tabRegs meanRegs setL_run)
open ExactMinCut.Section10.LevelTables8 (TabR tab_run cell_run means_run sxW)
open ExactMinCut.Section10.LevelMerge (pSt)
open ExactMinCut.Section10.LevelMerge2 (encZ)

variable {m : ℕ} [Nonempty (Fin m)] {D E0 M : ℕ} {cap : Fin m → ℝ} {L : List ℝ} {z₀ : ℤ}
  {g₀ : ℕ} {cz : ℕ → ℕ}

/-- **The slot-mean stage, with frame.** `LevelChain.meansStage_run`, also stating that word memory
outside the exponent and offset tables `[SX, SX + Ln)`, `[OR, OR + Ln)` is unchanged. -/
theorem meansStage_frame (hw : 1 ≤ w) {ω : ℕ → Bool} {Ln ZT SX OR CG Y DVA NB Smax : ℕ}
    (st : State) (hD : 1 ≤ D)
    -- the grid-code table (from `merge2_run`)
    (hcz : ∀ b, b ≤ M → cz b = encZ D E0 (pSt 1 D L z₀ g₀ b).1)
    (hz : ∀ b, b ≤ M → 0 ≤ (E0 : ℤ) + (pSt 1 D L z₀ g₀ b).1 / D)
    (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D) (hLM : ∀ i, i < Ln → i / m ≤ M)
    (hmemZ : ∀ b, b < NB → st.mem (ZT + b) = cz b) (hczw : ∀ b, b < NB → cz b + 1 < 2 ^ w)
    (hNB : ∀ k, k < Ln → k / m < NB) (hNB0 : 0 < NB)
    -- capacities and `dv`
    (hcap : ∀ e (he : e < m), st.rmem (CG + e) = cap ⟨e, he⟩)
    (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (hDVA : DVA < CG + m ∨ CG + (m + m) < DVA) (hDVAw : DVA < 2 ^ w)
    -- layout and word bounds
    (hZS : ZT + NB ≤ SX) (hSO : SX + Ln ≤ OR) (hOR : OR + Ln < 2 ^ w) (hmm : m + m < 2 ^ w)
    (hLnw : Ln < 2 ^ w) (hZTw : ZT < 2 ^ w) (hSXw : SX < 2 ^ w) (hDw : D + 1 + D < 2 ^ w)
    (hCG : CG + m + m < 2 ^ w) (hCY : CG + m + m < Y) (hY : Y + (Ln + Ln) + 1 < 2 ^ w)
    (hS : Smax < 2 ^ w) (hSm : ∀ i, i < Ln → sxW m D cz i ≤ Smax) :
    ∃ st' c, Run w p (meansStage Ln m ZT SX OR D CG Y DVA) st ω st' c ∧
      (∀ i, i < Ln → st'.rmem (Y + (i + i)) =
          2 ^ LevelTables7.sx m D E0 L z₀ g₀ i * LevelTables7.cv m D cap L z₀ g₀ i ∧
        st'.rmem (Y + (i + i) + 1) = LevelTables7.dv D E0) ∧
      (∀ a, (∀ i, i < Ln → a ≠ SX + i ∧ a ≠ OR + i) → st'.mem a = st.mem a) ∧
      st'.pos = st.pos := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (fun h => by
    subst h; exact (not_isEmpty_of_nonempty (Fin 0)) inferInstance)
  have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hOw : OR < 2 ^ w := by omega
  have hmw : m < 2 ^ w := by omega
  have hDw' : D < 2 ^ w := by omega
  have hCGw : CG < 2 ^ w := by omega
  have hYw : Y < 2 ^ w := by omega
  -- stage 1: registers of the table pass
  have q1 := setL_run (w := w) (p := p) (ω := ω) (tabRegs Ln m ZT SX OR D) st
    (by intro x hx; simp only [tabRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s1 : State := { st with regs := setRegs st.regs (tabRegs Ln m ZT SX OR D) } with hs1
  have hR1 : TabR Ln m ZT SX OR D s1 := by
    simp [TabR, hs1, setRegs, tabRegs, Function.update]
  have h200 : s1.regs 200 = 0 := by simp [hs1, setRegs, tabRegs, Function.update]
  -- stage 2: the table pass
  obtain ⟨s2, c2, q2, htab, hfr2, hrm2, hpos2, hR2, -⟩ :=
    tab_run (p := p) (ω := ω) hw (cz := cz) s1 hR1 h200 hm1 hNB hZS hSO hOR hmm
      (fun b hb => hmemZ b hb) hczw
  -- stage 3: register 222
  have q3 := setL_run (w := w) (p := p) (ω := ω) [(222, CG)] s2 (by simpa using hCGw)
  set s3 : State := { s2 with regs := setRegs s2.regs [(222, CG)] } with hs3
  obtain ⟨r201, r202, r203, r204, r205, r206⟩ := hR2
  have e202 : s3.regs 202 = m := by simp [hs3, setRegs, Function.update, r202]
  have e203 : s3.regs 203 = ZT := by simp [hs3, setRegs, Function.update, r203]
  have e206 : s3.regs 206 = D := by simp [hs3, setRegs, Function.update, r206]
  have e222 : s3.regs 222 = CG := by simp [hs3, setRegs, Function.update]
  -- the code at `ZT` survives the table pass
  have hZT2 : s2.mem ZT = cz 0 := by
    rw [hfr2 ZT (fun i hi => ⟨by omega, by omega⟩)]
    simpa using hmemZ 0 hNB0
  have hcw : s3.mem ZT < 2 ^ w := by
    have := hczw 0 hNB0
    simp only [hs3]; rw [hZT2]; omega
  -- stage 4: the cell pass
  obtain ⟨s4, c4, q4, hcell, hzero, hfr4, hmem4, hpos4, -, -⟩ :=
    cell_run (p := p) (ω := ω) hw s3 hD e202 e203 e206 e222 hcw hDw hCG
  -- stage 5: registers of `meanW`
  have q5 := setL_run (w := w) (p := p) (ω := ω) (meanRegs Ln OR SX CG Y) s4
    (by intro x hx; simp only [meanRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s5 : State := { s4 with regs := setRegs s4.regs (meanRegs Ln OR SX CG Y) } with hs5
  -- stage 6: `dv` into real register 21
  have hdv4 : s4.rmem DVA = LevelTables7.dv D E0 := by
    rw [hfr4 DVA (by omega)]
    simp only [hs3]; rw [hrm2]; simpa [hs1] using hdv
  have q6 := Run.rassign (w := w) (p := p) (ω := ω) (st := s5) (r := 21)
    (e := .load (.const DVA)) (v := LevelTables7.dv D E0)
    (by simp [RExpr.eval, Expr.eval, hDVAw, hs5, hdv4])
  set s6 : State := { s5 with rregs := Function.update s5.rregs 21 (LevelTables7.dv D E0) }
    with hs6
  -- stage 7: `meanW`
  have hcz0 : (s3.mem ZT) = cz 0 := by simp only [hs3]; exact hZT2
  obtain ⟨s7, c7, q7, hout, hmem7, hpos7, -⟩ :=
    means_run (p := p) (ω := ω) (Ln := Ln) (OR := OR) (SX := SX) (CG := CG) (Y := Y)
      (M := M) (L := L) (z₀ := z₀) (g₀ := g₀) (cap := cap) (E0 := E0) (Smax := Smax)
      hw s6 hD hcz hz hE hLM
      (fun i hi => by
        have h := htab i hi
        simp only [hs6, hs5, hmem4, hs3]; exact h)
      (fun e he => by
        simp only [hs6, hs5]
        rw [hfr4 (CG + e) (by omega)]
        simp only [hs3]; rw [hrm2]; simpa [hs1] using hcap e he)
      (fun e he => by
        simp only [hs6, hs5]
        have := hcell e he
        rw [show CG + (m + e) = CG + m + e by omega, this, hcz0]
        congr 1
        simp only [hs3]; rw [hrm2]; simpa [hs1] using hcap e he)
      (by simp only [hs6, hs5]; exact hzero)
      hS hSm hCY hY hOR (by omega)
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6])
  refine ⟨s7, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7))))), hout, fun a ha => ?_, ?_⟩
  · rw [hmem7]; simp only [hs6, hs5]; rw [hmem4]; simp only [hs3]; rw [hfr2 a ha]
  rw [hpos7]; simp only [hs6, hs5]; rw [hpos4]; simp only [hs3]; rw [hpos2]

end MeansFrame

/-! ## Mathematics for the chain -/

section ChainMath

open ExactMinCut.Section10.LevelMerge (pSt pStep PInv)
open ExactMinCut.Section10.LevelMerge2 (encZ)

/-- The grid index advances by at most one per pointer step. -/
lemma pSt_fst_le {D : ℕ} {L : List ℝ} {z₀ : ℤ} {g₀ : ℕ} (j : ℕ) :
    (pSt 1 D L z₀ g₀ j).1 ≤ z₀ + j := by
  induction j with
  | zero => simp [pSt]
  | succ j ih =>
    show (pStep 1 D L (pSt 1 D L z₀ g₀ j)).1 ≤ z₀ + (j + 1 : ℕ)
    unfold pStep
    push_cast
    split_ifs <;> simp <;> omega

/-- The exponent word of a grid index between `z₀` and `z₀ + M` is at most the one of `z₀ + M`. -/
lemma exp_le {D E0 : ℕ} (hD : 1 ≤ D) {z z' : ℤ} (h : z ≤ z') :
    ((E0 : ℤ) + z / D).toNat ≤ ((E0 : ℤ) + z' / D).toNat := by
  have : z / (D : ℤ) ≤ z' / (D : ℤ) := Int.ediv_le_ediv (by omega) h
  omega

/-- The code of a grid index, divided by `D`, is its exponent word. -/
lemma encZ_div {D E0 : ℕ} (hD : 1 ≤ D) (z : ℤ) :
    encZ D E0 z / D = ((E0 : ℤ) + z / D).toNat := by
  unfold encZ
  have h1 : (z % (D : ℤ)).toNat < D := by
    have := Int.emod_lt_of_pos z (show (0 : ℤ) < D by omega)
    have := Int.emod_nonneg z (show (D : ℤ) ≠ 0 by omega)
    omega
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]

lemma encZ_lt {D E0 : ℕ} (hD : 1 ≤ D) (z : ℤ) :
    encZ D E0 z < D * (((E0 : ℤ) + z / D).toNat + 1) := by
  unfold encZ
  have h1 : (z % (D : ℤ)).toNat < D := by
    have := Int.emod_lt_of_pos z (show (0 : ℤ) < D by omega)
    have := Int.emod_nonneg z (show (D : ℤ) ≠ 0 by omega)
    omega
  rw [Nat.mul_add, Nat.mul_one]; omega

/-- In a strictly increasing list, the number of entries `≤ t` is a pointer position for `t`. -/
lemma pinv_filter : ∀ (L : List ℝ), L.Pairwise (· < ·) → ∀ t : ℝ,
    PInv L (L.filter (fun y => decide (y ≤ t))).length t
  | [], _, t => ⟨by simp, fun i h => by simp at h, fun i h => by simp at h⟩
  | a :: L, hL, t => by
    have hL' := (List.pairwise_cons.1 hL).2
    have ha : ∀ y ∈ L, a < y := (List.pairwise_cons.1 hL).1
    obtain ⟨ih0, ih1, ih2⟩ := pinv_filter L hL' t
    by_cases hat : a ≤ t
    · rw [List.filter_cons_of_pos (by simpa using hat)]
      refine ⟨by simp; omega, fun i h hi => ?_, fun i h hi => ?_⟩
      · cases i with
        | zero => simpa using hat
        | succ i =>
          simp only [List.getElem_cons_succ]
          exact ih1 i _ (by simp at hi; omega)
      · cases i with
        | zero => simp at hi
        | succ i =>
          simp only [List.getElem_cons_succ]
          exact ih2 i _ (by simp at hi; omega)
    · have hnil : L.filter (fun y => decide (y ≤ t)) = [] :=
        List.filter_eq_nil_iff.2 (fun y hy => by
          have := ha y hy; simp only [decide_eq_true_eq]; linarith)
      rw [List.filter_cons_of_neg (by simpa using hat), hnil]
      refine ⟨by simp, fun i h hi => absurd hi (by simp), fun i h _ => ?_⟩
      cases i with
      | zero => simp only [List.getElem_cons_zero]; linarith
      | succ i =>
        simp only [List.getElem_cons_succ]
        have := ha _ (List.getElem_mem (by simpa using h))
        linarith

/-- The number of distinct tree times `≤ t` is the number of list entries `≤ t`. -/
lemma card_times {m : ℕ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {L : List ℝ}
    (hL : L.Pairwise (· < ·)) (hLm : ∀ y, y ∈ L ↔ ∃ f ∈ Tr, τ f = y) (t : ℝ) :
    ((Tr.filter (fun f => τ f ≤ t)).image τ).card =
      (L.filter (fun y => decide (y ≤ t))).length := by
  have hnd : (L.filter (fun y => decide (y ≤ t))).Nodup :=
    List.Nodup.filter _ (hL.imp (fun h => ne_of_lt h))
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, hLm]
  constructor
  · rintro ⟨f, ⟨hf, hft⟩, rfl⟩; exact ⟨⟨f, hf, rfl⟩, hft⟩
  · rintro ⟨⟨f, hf, rfl⟩, hft⟩; exact ⟨f, ⟨hf, hft⟩, rfl⟩

end ChainMath

/-! ## The whole chain -/

section Chain

variable {w : ℕ} {p : Program}

open ExactMinCut.Section09 ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
open ExactMinCut.Model.Programs (EdgesIn)
open ExactMinCut.Section10.LevelMerge (pSt PInv)
open ExactMinCut.Section10.LevelMerge2 (Hyp recK recP encZ)
open ExactMinCut.Section10.LevelTables5 (cf)

/-- **The level's table chain as one program.** `frontB` (tree times, gather, sort, tie groups,
group-end table), `midC` (`Tb`, merge with grid codes, batch-`0` count), `tablesK` (`TL`, `TO`),
`LevelChain.meansStage` (slot means). Word layout from `B`: `IA = B`, `OA = B + m`, `GZ = B + 2m`,
`GA = B + 2m + 1`, `SA = B + 3m + 1`, `KA = B + 4m + 3`, `GC = B + 4m + 4`, `PA = B + 4m + 5`,
`BR = B + 4m + 6` (records `[BR, BR + 2M)`, grid codes `ZT = BR + 2M`, `M + 1` words),
`SX = BR + 3M + 1`, offsets `SX + Ln`, `TL = SX + 2Ln`, `TO = TL + m`. Real layout: capacities and
batch-`0` cells at `CB` (`[CB, CB + 2m]`), `TD = RB`, `DA = RB + m`, slot means at `Y`. -/
def chain (m FB CB PB B RB D E0 K M G0A ONE Ln Y DVA : ℕ) (z₀ : ℤ) : Stmt :=
  .seq (frontB m FB CB PB B RB) <|
  .seq (midC D E0 K M (B + 3 * m + 1) (B + m) RB (B + 4 * m + 6) (B + 4 * m + 4) G0A ONE
    (B + 4 * m + 5) z₀) <|
  .seq (tablesK (B + 4 * m + 3) (B + m) (B + 4 * m + 3 * M + 2 * Ln + 7) M (B + 4 * m + 6)
    (B + 3 * m + 3) (B + 5 * m + 3 * M + 2 * Ln + 7) (B + 4 * m + 5)) <|
  LevelChain.meansStage Ln m (B + 4 * m + 2 * M + 6) (B + 4 * m + 3 * M + 7)
    (B + 4 * m + 3 * M + Ln + 7) D CB Y DVA

/-- **The level's table chain, run end to end.** From the input data in memory — tree flags `fl`
(`FB`), priorities `R` (`PB`), capacities `cap` (real, `CB`), the edge table and the identity order
table of `TabInE`, the number `g₀` of distinct tree times `≤ t₀` (`G0A`), the real `1` (`ONE`) and
`dv` (`DVA`) — and layout / word-size facts only, the chain halts for every bit stream with

* `LevelStopE3.TabInE eId G (lumpSL idL (gridSet 1 D) Tr τ cap t₀)` on the final word memory, and
* slot values `y`, `d` at `Y + 2k`, `Y + 2k + 1` (`k < Ln`) with
  `mean (slotBatch k) (slotEdgeE eId k) = y k / d k`, `d k > 0`, `y k ≥ 0` — `SlotIn`'s `ys`/`ds`
  fields and the level's mean hypothesis;

the stream position is unchanged. -/
theorem chain_run (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M G0A ONE Ln Y DVA Rmax Ev H ORD g₀ : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl R : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    -- input data in memory
    (hfl : ∀ f, f < m → st.mem (FB + f) = fl f) (hpr : ∀ f, f < m → st.mem (PB + f) = R f)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hG0 : st.mem G0A = g₀) (hONE : st.rmem ONE = 1)
    (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    -- the initial trees, their times, the batch-0 groups
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ R f * cap f))
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
    (hg₀ : g₀ = ((Tr.filter (fun f => τ f ≤ t₀)).image τ).card)
    -- the level's grid and start time
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hz₀ : t₀ < gIdx 1 D z₀)
    (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hLM : ∀ i, i < Ln → i / m ≤ M)
    -- word sizes
    (hRm : Rmax < 2 ^ w) (hR : ∀ f, R f ≤ Rmax)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * Ln + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + (Ln + Ln) + 1 < 2 ^ w)
    -- layout
    (hFB : FB + m ≤ B) (hPB : PB + m ≤ B) (hG0B : G0A < B) (hEB : 2 * m ≤ B)
    (hORD : ORD + m ≤ B) (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y)
    (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * Ln + 9 ≤ H) (hHE : H + Ln ≤ Ev) :
    ∃ st' c, Run w p (chain m FB CB PB B RB D E0 K M G0A ONE Ln Y DVA z₀) st ω st' c ∧
      LevelStopE3.TabInE LevelStopE.eId Gr (lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀)
        Ln Ev H (B + 5 * m + 3 * M + 2 * Ln + 7) (B + 4 * m + 3 * M + 2 * Ln + 7) ORD st'.mem ∧
      (∃ y d : ℕ → ℝ, (∀ k, k < Ln → st'.rmem (Y + (k + k)) = y k) ∧
        (∀ k, k < Ln → st'.rmem (Y + (k + k) + 1) = d k) ∧
        (∀ k, ((lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀).mean
          (slotBatch (E := Fin m) k) (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
        (∀ k, 0 < d k) ∧ (∀ k, 0 ≤ y k)) ∧
      st'.pos = st.pos := by
  have hm0 : 0 < m := Fin.pos_iff_nonempty.2 inferInstance
  have hw1 : 1 ≤ w := by omega
  set c : ℕ → ℝ := fun f => if h : f < m then cap ⟨f, h⟩ else 0 with hcdef
  have hcin : ∀ f (hf : f < m), c f = cap ⟨f, hf⟩ := fun f hf => by simp [hcdef, hf]
  -- 1. the front
  obtain ⟨sF, cF, qF, hOAF, hTDF, hKAF, hGCF, hStF, hgeF, hfrF, hrfF, hpF⟩ :=
    frontB_run (p := p) (ω := ω) (m := m) (FB := FB) (CB := CB) (PB := PB) (B := B) (RB := RB)
      (fl := fl) (R := R) (c := c) hw st hRm hR hFB hPB (by omega) (by omega) hRBw
      (fun f hf => ⟨hfl f hf, hpr f hf, by rw [hcapm f hf, hcin f hf]⟩)
      (fun f hf hne => by rw [hcin f hf]; exact hcapT _ ((hTr ⟨f, hf⟩).2 hne))
  set k := kT fl m with hkdef
  set ds := dsT fl R c m with hdsdef
  set T : ℝ := 1024 * (K : ℝ) with hTdef
  set d := dTree fl R c m with hddef
  set pos := posT fl R c m with hposdef
  set idf : ℕ → Fin m := fun x => ⟨(trs fl m).getD x 0 % m, Nat.mod_lt _ hm0⟩ with hidfdef
  have hk : k ≤ m := length_trs_le fl m
  have hidf : ∀ x, x < k → (idf x : ℕ) = (trs fl m).getD x 0 := fun x hx =>
    Nat.mod_eq_of_lt (getD_trs_lt hx)
  have hmemx : ∀ x, x < k → (trs fl m).getD x 0 ∈ trs fl m := fun x hx => by
    rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
  have hxTr : ∀ x, x < k → idf x ∈ Tr := fun x hx => by
    rw [hTr]; rw [hidf x hx]; exact (mem_trs.1 (hmemx x hx)).2
  have hcx : ∀ x, x < k → c ((trs fl m).getD x 0) = cap (idf x) := fun x hx => by
    rw [hcin _ (getD_trs_lt hx)]; congr 1; exact Fin.ext (hidf x hx).symm
  have hdx : ∀ x, x < k → d x = 2 ^ R (idf x) * cap (idf x) := fun x hx => by
    simp only [hddef, dTree]; rw [hcx x hx, hidf x hx]
  have hdpos : ∀ x, x < k → 0 < d x := fun x hx => by
    rw [hdx x hx]; have := hcapT _ (hxTr x hx); positivity
  have hposs : ∀ r, r < k → pos r < k ∧ LevelTables2.rank d k (pos r) = r := fun r hr =>
    posR_spec hr
  have hTr' : Tr = (Finset.range k).image idf := by
    ext f
    rw [hTr, Finset.mem_image]
    constructor
    · intro hf
      have hmem : (f : ℕ) ∈ trs fl m := mem_trs.2 ⟨f.2, hf⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨x, Finset.mem_range.2 hx, Fin.ext ?_⟩
      rw [hidf x hx, List.getD_eq_getElem _ _ hx, hxe]
    · rintro ⟨x, hx, rfl⟩
      have := hxTr x (Finset.mem_range.1 hx)
      rwa [hTr] at this
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hT : 0 < T := by simp only [hTdef]; positivity
  have hτ' : ∀ x, x < k → τ (idf x) = T / d x := fun x hx => by
    rw [hτ _ (hxTr x hx), hdx x hx]
  have hmono : ∀ x y, x < k → y < k → x < y → idf x < idf y := by
    intro x y hx hy hxy
    rw [Fin.lt_def, hidf x hx, hidf y hy, List.getD_eq_getElem _ _ hx,
      List.getD_eq_getElem _ _ hy]
    exact List.pairwise_iff_getElem.1 (trs_sorted fl m) x y hx hy hxy
  set L := LevelTables6.Lg k d T pos with hLdef
  have hLp : L.Pairwise (· < ·) := LevelTables6.pairwise' hT hdpos hposs
  have hLm : ∀ y, y ∈ L ↔ ∃ f ∈ Tr, τ f = y := LevelTables6.memL hT hdpos hposs hTr' hτ'
  have hg₀P : PInv L g₀ t₀ := by
    rw [hg₀, card_times hLp hLm]; exact pinv_filter L hLp t₀
  -- 2. the tie tables are the merge inputs
  have hed : ∀ r, r < k → edT fl R c m r = (idf (pos r) : ℕ) := fun r hr => by
    rw [hidf _ (hposs r hr).1]; rfl
  have hedm : ∀ r, r < k → edT fl R c m r < m := fun r hr => by
    rw [hed r hr]; exact (idf (pos r)).2
  have hdsr : ∀ r, r < k → ds r = d (pos r) := fun r _ => rfl
  obtain ⟨hlen, hLv, hdg, hps, he, hdd, hposf⟩ :=
    LevelSchedule.tie_tables (ds := ds) (k := k) (OA := B + m) (TD := RB) (SA := B + 3 * m + 1)
      (K := K) (mem := sF.mem) (rmem := sF.rmem) hStF
      (fun r hr => by
        rw [hOAF r hr, hTDF _ (hedm r hr) (by
          rw [hed r hr, ← hTr]; exact hxTr _ (hposs r hr).1)]
        rw [hdsr r hr, hdx _ (hposs r hr).1, hed r hr, hcin _ (idf (pos r)).2])
      (fun r hr => by rw [hdsr r hr]; exact hdpos _ (hposs r hr).1)
  set G := gc ds k with hGdef
  have hGk : G ≤ k := gc_le k
  have hlen' : L.length = G := hlen
  have hg₀G : g₀ ≤ G := by have := hg₀P.1; omega
  set Smax := ((E0 : ℤ) + (z₀ + M) / D).toNat with hSmax
  have hexp : ∀ j, j ≤ M → ((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D).toNat ≤ Smax := fun j hj =>
    exp_le hD (by have := pSt_fst_le (D := D) (L := L) (z₀ := z₀) (g₀ := g₀) j; omega)
  have hz0 : ∀ j, 0 ≤ (E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D := fun j => by
    have h1 := LevelTables7.pSt_ge (D := D) (L := L) (z₀ := z₀) (g₀ := g₀) j
    have : (z₀ - 1) / (D : ℤ) ≤ (pSt 1 D L z₀ g₀ j).1 / (D : ℤ) :=
      Int.ediv_le_ediv (by omega) (by omega)
    omega
  have hSmw : D * (Smax + 1) + D < 2 ^ w := hSw
  have hD2 : 2 * D + 1 ≤ 1024 * K * (2 * D) := by nlinarith
  have Hm : Hyp w D E0 K G M (B + 3 * m + 1) (B + m) RB (B + 4 * m + 6) Smax L z₀ g₀
      (LevelSchedule.posf ds k) (fun g => sF.mem (B + m + LevelSchedule.posf ds k g))
      (fun g => ds (LevelSchedule.posf ds k g)) sF.mem sF.rmem :=
    { hw := hw1, hD := hD, hlen := hlen', hg₀ := hg₀G, hL := hLv, hdg := hdg, hps := hps,
      he := he, hd := hdd, hSAB := by omega,
      hOAB := fun g hg => by have := hposf g hg; omega
      hTDw := fun g hg => by
        have h1 := hposf g hg
        show RB + sF.mem (B + m + LevelSchedule.posf ds k g) < 2 ^ w
        rw [hOAF _ h1]; have := hedm _ h1; omega
      hBR := by omega, hD2 := by omega, hz := fun j _ => hz0 j
      hs := fun j hj => by
        have h1 := hexp j hj
        have : D * (((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D).toNat + 1) ≤ D * (Smax + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      hSm := hexp }
  -- 3. the middle
  obtain ⟨sM, cM, qM, hrec, hcode, hPAM, hfrM, hrmM, hpM⟩ :=
    midC_run (p := p) (ω := ω) (GC := B + 4 * m + 4) (G0A := G0A) (ONE := ONE)
      (PA := B + 4 * m + 5) sF Hm hGCF (by rw [hfrF _ (Or.inl hG0B), hG0])
      (by rw [hrfF _ (Or.inl (by omega)), hONE]) hN hE0w (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
  have hPA : sM.mem (B + 4 * m + 5) = cntG ds k g₀ := by
    rw [hPAM, show B + 3 * m + 1 + 1 + g₀ = B + 3 * m + 1 + g₀ + 1 by omega, hgeF g₀ hg₀G]
  -- 4. the tree tables
  have hbM : ∀ a, a < B + 4 * m + 5 → sM.mem a = sF.mem a := fun a ha =>
    hfrM a (Or.inl (by omega)) (by omega)
  have htree : ∀ j, j < M → recK D L (pSt 1 D L z₀ g₀ j) ≠ 0 →
      B + 3 * m + 3 + recP D E0 L (pSt 1 D L z₀ g₀ j) < B + 4 * m + 3 * M + 2 * Ln + 7 ∧
      sM.mem (B + 3 * m + 3 + recP D E0 L (pSt 1 D L z₀ g₀ j)) =
        cntG ds k (recP D E0 L (pSt 1 D L z₀ g₀ j) + 1) := by
    intro j _ hk0
    have ht : LevelMerge2.isTree D L (pSt 1 D L z₀ g₀ j) := by
      by_contra h; simp [recK, h] at hk0
    have hp : recP D E0 L (pSt 1 D L z₀ g₀ j) = (pSt 1 D L z₀ g₀ j).2 := by
      simp [recP, ht]
    have hlt : (pSt 1 D L z₀ g₀ j).2 + 1 ≤ G := by rw [← hlen']; exact ht.1
    rw [hp]
    refine ⟨by omega, ?_⟩
    rw [hbM _ (by omega), show B + 3 * m + 3 + (pSt 1 D L z₀ g₀ j).2 =
      B + 3 * m + 1 + ((pSt 1 D L z₀ g₀ j).2 + 1) + 1 by omega]
    exact hgeF _ hlt
  obtain ⟨sT, cT, qT, hTLT, hTO0, hTOs, hbelT, hrmT, hpT⟩ :=
    tablesK_run (p := p) (ω := ω) (k := k) (KA := B + 4 * m + 3) (OA := B + m)
      (TL := B + 4 * m + 3 * M + 2 * Ln + 7) (NR := M) (BR := B + 4 * m + 6)
      (GE := B + 3 * m + 3) (TO := B + 5 * m + 3 * M + 2 * Ln + 7) (PA := B + 4 * m + 5)
      (kind := fun j => recK D L (pSt 1 D L z₀ g₀ j))
      (pay := fun j => recP D E0 L (pSt 1 D L z₀ g₀ j))
      (ge := fun g => cntG ds k (g + 1)) hw1 sM
      (by rw [hbM _ (by omega)]; exact hKAF) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun j hj => (hrec j hj).1) (fun j hj => (hrec j hj).2)
      htree
  -- 5. the slot means
  set cz : ℕ → ℕ := fun b => encZ D E0 (pSt 1 D L z₀ g₀ b).1 with hczdef
  have hczb : ∀ b, b ≤ M → cz b / D ≤ Smax := fun b hb => by
    simp only [hczdef]; rw [encZ_div hD]; exact hexp b hb
  have hczw : ∀ b, b < M + 1 → cz b + 1 < 2 ^ w := fun b hb => by
    have h1 := encZ_lt (E0 := E0) hD (pSt 1 D L z₀ g₀ b).1
    have h2 := hexp b (by omega)
    have : D * (((E0 : ℤ) + (pSt 1 D L z₀ g₀ b).1 / D).toNat + 1) ≤ D * (Smax + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [hczdef]; omega
  have hrS : ∀ a, a < RB → sT.rmem a = st.rmem a := fun a ha => by
    rw [hrmT, hrmM, hrfF a (Or.inl ha)]
  obtain ⟨sS, cS, qS, hout, hfrS, hpS⟩ :=
    meansStage_frame (p := p) (ω := ω) (m := m) (D := D) (E0 := E0) (M := M) (cap := cap)
      (L := L) (z₀ := z₀) (g₀ := g₀) (cz := cz) hw1 (Ln := Ln) (ZT := B + 4 * m + 2 * M + 6)
      (SX := B + 4 * m + 3 * M + 7) (OR := B + 4 * m + 3 * M + Ln + 7) (CG := CB) (Y := Y)
      (DVA := DVA) (NB := M + 1) (Smax := Smax) sT hD (fun b _ => rfl) (fun b _ => hz0 b) hE hLM
      (fun b hb => by
        rw [hbelT _ (by omega), show B + 4 * m + 2 * M + 6 + b = B + 4 * m + 6 + 2 * M + b by omega]
        exact hcode b (by omega))
      hczw (fun i hi => by have := hLM i hi; omega) (by omega)
      (fun e he => by rw [hrS _ (by omega)]; exact hcapm e he)
      (by rw [hrS _ (by omega)]; exact hdv) (Or.inl (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hY
      (by have : Smax + 1 ≤ D * (Smax + 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega)
      (fun i hi => by
        unfold LevelTables8.sxW
        split_ifs
        · exact (Nat.div_le_div_right (Nat.sub_le _ _)).trans (hczb 0 (Nat.zero_le _))
        · exact hczb _ (by have := hLM i hi; omega))
  -- 6. assembly
  have hSfr : ∀ a, (a < B + 4 * m + 3 * M + 7 ∨ B + 4 * m + 3 * M + 2 * Ln + 7 ≤ a) →
      sS.mem a = sT.mem a := fun a ha => hfrS a (fun i hi => ⟨by omega, by omega⟩)
  have hbel : ∀ a, a < B → sS.mem a = st.mem a := fun a ha => by
    rw [hSfr a (Or.inl (by omega)), hbelT a (by omega), hbM a (by omega), hfrF a (Or.inl ha)]
  have hTab := LevelTables6.tabInE_merge hT hdpos hposs hTr' hτ' hD ht₀ hz₀ hz₀' hg₀P hmono Gr cap
    (L := Ln) (Ev := Ev) (H := H) (TO := B + 5 * m + 3 * M + 2 * Ln + 7)
    (TL := B + 4 * m + 3 * M + 2 * Ln + 7) (OR := ORD) (NR := M)
    (kind := fun j => recK D L (pSt 1 D L z₀ g₀ j))
    (pay := fun j => recP D E0 L (pSt 1 D L z₀ g₀ j)) (M := sS.mem)
    (fun j _ => rfl) (fun j _ => rfl)
    (fun r hr => by
      rw [hSfr _ (Or.inr (by omega)), hTLT r hr, hbM _ (by omega), hOAF r hr, hed r hr])
    (by rw [hSfr _ (Or.inr (by omega))]; exact hTO0)
    (fun b hb => by
      rw [hSfr _ (Or.inr (by omega)), hTOs b hb, hPA]; rfl)
    hLM (by omega) (by omega)
    (fun j => by
      have hj := j.2
      rw [hbel _ (by omega), hbel _ (by omega)]; exact edges j)
    (by omega) hHE
    (fun j hj => by rw [hbel _ (by omega)]; exact ord j hj) (by omega)
  obtain ⟨hys, hds, hmean, hdpos'⟩ := LevelTables7.slotIn_means (Tr := Tr) (τ := τ) (t₀ := t₀)
    hD ht₀ hcap hz₀ hz₀' hLp hLm hg₀P hE (rmem := sS.rmem) (Y := Y) (Ln := Ln) hout
  refine ⟨sS, _, qF.seq (qM.seq (qT.seq qS)), hTab, ⟨_, _, hys, hds, hmean, hdpos',
    fun i => LevelTables7.y_nonneg hD hcap i⟩, ?_⟩
  rw [hpS, hpT, hpM, hpF]

end Chain

end

end ExactMinCut.Section10.LevelChain3

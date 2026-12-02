import Mathlib
import ExactMinCut.Section08.RoundedCallRecover

/-!
# §8.3 record building: from the generated occurrences and the initial tree to the key records

Paper reference: §8.3 ("An ordinary occurrence stores a doubled priority register `A` … An
initial-tree edge uses the pair `(κ_f, 2D)`"). The generator (`GenProgram.genProg`) leaves the
occurrence list `(edge, r, k)` at `E, E + 3, …` (count in register `25`) and the registers
`A = 2^r d_edge` at `AR, AR + 1, …`. The recovery (`RoundedCallRecover.recoverProg`) reads records
`(kind, edge, k, copy)` at `R + 4j` and the registers `A_j` at `AR + j`. The program `buildProg`
writes

* for occurrence `s < N_occ`: the record `(1, edge_s, k_s, s)`;
* for initial-tree edge `t < T` (identifiers at `TL + t`, values `κ_f` at real address `KA + t`):
  the record `(0, f_t, 2D, t)` at index `N_occ + t`, and `A_{N_occ + t} = κ_{f_t}`;
* register `100 := N_occ + T`.

`buildProg_run`: the exact memory contents afterwards, the frames, and cost
`≤ 70 (N_occ + T) + 60`.

The generic tool is `blkLoop_run`: a loop writing four words per index through value expressions
that read only memory outside the block being written.
-/

namespace ExactMinCut.Section08.RoundedCall

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame ExactMinCut.Section08.RecoverSort Classical

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-! ### Blocks of four words -/

/-- Memory `M` with the block `[B, B + 4k)` overwritten: word `B + 4j + f` holds `g j f`. -/
def blk (M : ℕ → ℕ) (B k : ℕ) (g : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  fun a => if B ≤ a ∧ a < B + 4 * k then g ((a - B) / 4) ((a - B) % 4) else M a

lemma blk_zero (M : ℕ → ℕ) (B : ℕ) (g : ℕ → ℕ → ℕ) : blk M B 0 g = M := by
  funext a; simp only [blk]; split_ifs <;> first | rfl | omega

lemma blk_succ (M : ℕ → ℕ) (B k : ℕ) (g : ℕ → ℕ → ℕ) :
    Function.update (Function.update (Function.update (Function.update (blk M B k g)
      (B + 4 * k) (g k 0)) (B + 4 * k + 1) (g k 1)) (B + 4 * k + 2) (g k 2)) (B + 4 * k + 3)
      (g k 3) = blk M B (k + 1) g := by
  funext a
  simp only [Function.update_apply, blk]
  by_cases h3 : a = B + 4 * k + 3
  · subst h3; simp only [↓reduceIte]
    rw [ite_eq_left (by omega)]; congr 1 <;> omega
  rw [ite_eq_right h3]
  by_cases h2 : a = B + 4 * k + 2
  · subst h2; simp only [↓reduceIte]
    rw [ite_eq_left (by omega)]; congr 1 <;> omega
  rw [ite_eq_right h2]
  by_cases h1 : a = B + 4 * k + 1
  · subst h1; simp only [↓reduceIte]
    rw [ite_eq_left (by omega)]; congr 1 <;> omega
  rw [ite_eq_right h1]
  by_cases h0 : a = B + 4 * k
  · subst h0; simp only [↓reduceIte]
    rw [ite_eq_left (by omega)]; congr 1 <;> omega
  rw [ite_eq_right h0]
  split_ifs <;> first | rfl | omega

lemma blk_at (M : ℕ → ℕ) (B k : ℕ) (g : ℕ → ℕ → ℕ) {j f : ℕ} (hj : j < k) (hf : f < 4) :
    blk M B k g (B + (4 * j + f)) = g j f := by
  simp only [blk]; rw [ite_eq_left (by omega)]; congr 1 <;> omega

lemma blk_out (M : ℕ → ℕ) (B k : ℕ) (g : ℕ → ℕ → ℕ) {a : ℕ} (ha : a < B ∨ B + 4 * k ≤ a) :
    blk M B k g a = M a := by
  simp only [blk]; rw [ite_eq_right (by omega)]

/-! ### The four-word loop -/

/-- Store `v` at `r182 + f`. -/
def stF (f : ℕ) (v : Expr) : Stmt := .store (.bin .add (.reg 182) (.const f)) v

/-- The body: `r182 := r185 + 4·r180`, four stores, `r180 += 1`. -/
def blkBody (v : ℕ → Expr) : Stmt :=
  .seq (.assign 182 (.bin .add (.reg 185) (.bin .mul (.const 4) (.reg 180)))) <|
  .seq (stF 0 (v 0)) <| .seq (stF 1 (v 1)) <| .seq (stF 2 (v 2)) <| .seq (stF 3 (v 3)) <|
  .assign 180 (.bin .add (.reg 180) (.const 1))

/-- The loop over `r180 < r_bnd`. -/
def blkLoop (bnd : ℕ) (v : ℕ → Expr) : Stmt := .loop (.bin .lt (.reg 180) (.reg bnd)) (blkBody v)

/-- The loop's invariant at index `j`. -/
structure BInv (st0 : State) (B K j : ℕ) (g : ℕ → ℕ → ℕ) (st : State) : Prop where
  regs : ∀ r, r ≠ 180 → r ≠ 182 → st.regs r = st0.regs r
  ctr : st.regs 180 = j
  mem : st.mem = blk st0.mem B j g
  rmem : st.rmem = st0.rmem
  pos : st.pos = st0.pos

theorem blkLoop_run {bnd B K S : ℕ} {v : ℕ → Expr} {g : ℕ → ℕ → ℕ} (hw : 1 < 2 ^ w)
    (hB : B + 4 * K + 4 < 2 ^ w) (st0 : State) (hbnd : st0.regs bnd = K) (h185 : st0.regs 185 = B)
    (hb180 : bnd ≠ 180) (hb182 : bnd ≠ 182) (hS : ∀ f, f < 4 → (v f).size ≤ S)
    (hval : ∀ (s : State) (j f : ℕ), f < 4 → (∀ r, r ≠ 180 → r ≠ 182 → s.regs r = st0.regs r) →
      s.regs 180 = j → j < K → (∀ a, (a < B ∨ B + 4 * K ≤ a) → s.mem a = st0.mem a) →
      (v f).eval w s = some (g j f)) :
    ∀ (k j : ℕ) (st : State), j + k = K → BInv st0 B K j g st →
      ∃ st' c, Run w p (blkLoop bnd v) st ω st' c ∧ c ≤ k * (4 * S + 40) + 4 ∧
        BInv st0 B K K g st' := by
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  intro k
  induction k with
  | zero =>
    intro j st hjk hI
    have hjK : j = K := by omega
    subst hjK
    refine ⟨st, _, Run.loop_exit (by
      simp [Expr.eval, BinOp.eval, hI.ctr, hI.regs bnd hb180 hb182, hbnd]), by simp [Expr.size],
      hI⟩
  | succ k ih =>
    intro j st hjk hI
    have hj : j < K := by omega
    have r185 : st.regs 185 = B := by rw [hI.regs 185 (by omega) (by omega), h185]
    have hmout : ∀ (M : ℕ → ℕ), M = blk st0.mem B j g →
        ∀ a, (a < B ∨ B + 4 * K ≤ a) → M a = st0.mem a := fun M hM a ha => by
      rw [hM, blk_out _ _ _ _ (by omega)]
    set a0 := B + 4 * j
    have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 182) (st := st)
      (e := .bin .add (.reg 185) (.bin .mul (.const 4) (.reg 180))) (v := a0)
      (by simp [Expr.eval, BinOp.eval, r185, hI.ctr, a0, show (4 : ℕ) < 2 ^ w by omega,
        show 4 * j < 2 ^ w by omega, show B + 4 * j < 2 ^ w by omega])
    set s1 := setR st 182 a0
    have rg1 : ∀ r, r ≠ 180 → r ≠ 182 → s1.regs r = st0.regs r := fun r a b => by
      simp only [s1, setR]; rw [Function.update_of_ne b]; exact hI.regs r a b
    have c1 : s1.regs 180 = j := by
      simp only [s1, setR]; rw [Function.update_of_ne (by omega)]; exact hI.ctr
    have h182 : s1.regs 182 = a0 := by simp [s1, setR]
    -- a store step, generically
    have stp : ∀ (f : ℕ) (s : State), f < 4 → (∀ r, r ≠ 180 → r ≠ 182 → s.regs r = st0.regs r) →
        s.regs 180 = j → s.regs 182 = a0 →
        (∀ a, (a < B ∨ B + 4 * K ≤ a) → s.mem a = st0.mem a) →
        Run w p (stF f (v f)) s ω
          { s with mem := Function.update s.mem (a0 + f) (g j f), touched := s.touch (a0 + f) }
          ((Expr.bin .add (.reg 182) (.const f)).size + (v f).size + 1) :=
        fun f s hf hr hc h2 hm =>
      Run.store (w := w) (p := p) (ω := ω) (st := s)
        (a := .bin .add (.reg 182) (.const f)) (e := v f) (x := a0 + f) (v := g j f)
        (by simp [Expr.eval, BinOp.eval, h2, show f < 2 ^ w by omega,
          show a0 + f < 2 ^ w by omega])
        (hval s j f hf hr hc hj hm)
    have q2 := stp 0 s1 (by omega) rg1 c1 h182 (hmout s1.mem hI.mem)
    set s2 : State := ({ s1 with mem := Function.update s1.mem (a0 + 0) (g j 0), touched := s1.touch (a0 + 0) })
    have q3 := stp 1 s2 (by omega) rg1 c1 h182 (fun a ha => by
      by_cases h : a = a0 + 0
      · exfalso; omega
      · simp only [s2]; rw [Function.update_of_ne h]; exact hmout s1.mem hI.mem a ha)
    set s3 : State := ({ s2 with mem := Function.update s2.mem (a0 + 1) (g j 1), touched := s2.touch (a0 + 1) })
    have m3 : ∀ a, (a < B ∨ B + 4 * K ≤ a) → s3.mem a = st0.mem a := fun a ha => by
      simp only [s3, s2]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hmout s1.mem hI.mem a ha
    have q4 := stp 2 s3 (by omega) rg1 c1 h182 m3
    set s4 : State := ({ s3 with mem := Function.update s3.mem (a0 + 2) (g j 2), touched := s3.touch (a0 + 2) })
    have m4 : ∀ a, (a < B ∨ B + 4 * K ≤ a) → s4.mem a = st0.mem a := fun a ha => by
      simp only [s4]; rw [Function.update_of_ne (by omega)]; exact m3 a ha
    have q5 := stp 3 s4 (by omega) rg1 c1 h182 m4
    set s5 : State := ({ s4 with mem := Function.update s4.mem (a0 + 3) (g j 3), touched := s4.touch (a0 + 3) })
    have q6 := run_assign (w := w) (p := p) (ω := ω) (r := 180) (st := s5)
      (e := .bin .add (.reg 180) (.const 1)) (v := j + 1)
      (by simp [s5, s4, s3, s2, Expr.eval, BinOp.eval, c1, hw, show j + 1 < 2 ^ w by omega])
    set s6 := setR s5 180 (j + 1)
    have hI6 : BInv st0 B K (j + 1) g s6 := by
      refine ⟨fun r a b => ?_, by simp [s6, setR], ?_, ?_, ?_⟩
      · simp only [s6, setR]; rw [Function.update_of_ne a]; exact rg1 r a b
      · simp only [s6, s5, s4, s3, s2, setR, s1, hI.mem]
        rw [← blk_succ]; simp [a0, add_assoc]
      · simp [s6, s5, s4, s3, s2, s1, setR, hI.rmem]
      · simp [s6, s5, s4, s3, s2, s1, setR, hI.pos]
    obtain ⟨st', c', hr, hc', hI'⟩ := ih (j + 1) s6 (by omega) hI6
    have hg : (Expr.bin .lt (.reg 180) (.reg bnd)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, hI.ctr, hI.regs bnd hb180 hb182, hbnd, hj, hw]
    have hbody : Run w p (blkBody v) st ω s6 _ :=
      q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q6))))
    refine ⟨st', _, Run.loop_iter hg one_ne_zero hbody hr, ?_, hI'⟩
    have := hS 0 (by omega); have := hS 1 (by omega); have := hS 2 (by omega)
    have := hS 3 (by omega)
    simp only [Expr.size] at hc' ⊢
    have : (k + 1) * (4 * S + 40) = k * (4 * S + 40) + (4 * S + 40) := by ring
    omega

/-! ### Copying a block of reals -/

/-- Real memory `rm` with `[Dst, Dst + t)` overwritten by `[Src, Src + t)`. -/
def rcp (rm : ℕ → ℝ) (Dst Src t : ℕ) : ℕ → ℝ :=
  fun a => if Dst ≤ a ∧ a < Dst + t then rm (Src + (a - Dst)) else rm a

lemma rcp_zero (rm : ℕ → ℝ) (Dst Src : ℕ) : rcp rm Dst Src 0 = rm := by
  funext a; simp only [rcp]; split_ifs <;> first | rfl | omega

/-- `rmem[r186 + r180] := rmem[r192 + r180]; r180 += 1`. -/
def rcBody : Stmt :=
  .seq (.rstore (.bin .add (.reg 186) (.reg 180)) (.load (.bin .add (.reg 192) (.reg 180))))
    (.assign 180 (.bin .add (.reg 180) (.const 1)))

/-- The copy loop over `r180 < r191`. -/
def rcLoop : Stmt := .loop (.bin .lt (.reg 180) (.reg 191)) rcBody

theorem rcLoop_run {Dst Src T : ℕ} (hw : 1 < 2 ^ w) (hD : Dst + T < 2 ^ w) (hS : Src + T < 2 ^ w)
    (hdis : Src + T ≤ Dst ∨ Dst + T ≤ Src) (st0 : State) (h191 : st0.regs 191 = T)
    (h186 : st0.regs 186 = Dst) (h192 : st0.regs 192 = Src) :
    ∀ (k j : ℕ) (st : State), j + k = T → (∀ r, r ≠ 180 → st.regs r = st0.regs r) →
      st.regs 180 = j → st.mem = st0.mem → st.rmem = rcp st0.rmem Dst Src j →
      st.pos = st0.pos →
      ∃ st' c, Run w p rcLoop st ω st' c ∧ c ≤ k * 20 + 4 ∧
        (∀ r, r ≠ 180 → st'.regs r = st0.regs r) ∧ st'.regs 180 = T ∧ st'.mem = st0.mem ∧
        st'.rmem = rcp st0.rmem Dst Src T ∧ st'.pos = st0.pos := by
  intro k
  induction k with
  | zero =>
    intro j st hjk hr h180 hm hrm hp
    have : j = T := by omega
    subst this
    exact ⟨st, _, Run.loop_exit (by simp [Expr.eval, BinOp.eval, h180, hr 191 (by omega), h191]),
      by simp [Expr.size], hr, h180, hm, hrm, hp⟩
  | succ k ih =>
    intro j st hjk hr h180 hm hrm hp
    have hj : j < T := by omega
    have q1 := run_rstore (w := w) (p := p) (ω := ω) (st := st)
      (a := .bin .add (.reg 186) (.reg 180)) (e := .load (.bin .add (.reg 192) (.reg 180)))
      (x := Dst + j) (v := st0.rmem (Src + j))
      (by simp [Expr.eval, BinOp.eval, hr 186 (by omega), h186, h180,
        show Dst + j < 2 ^ w by omega])
      (by
        simp only [RExpr.eval, Expr.eval, BinOp.eval, hr 192 (by omega), h192, h180,
          show Src + j < 2 ^ w by omega, ↓reduceIte, Option.map_some, hrm, rcp]
        rw [ite_eq_right (by omega)])
    set s1 : State := ({ st with rmem := Function.update st.rmem (Dst + j) (st0.rmem (Src + j)), touched := st.touch (Dst + j) })
    have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 180) (st := s1)
      (e := .bin .add (.reg 180) (.const 1)) (v := j + 1)
      (by simp [s1, Expr.eval, BinOp.eval, h180, hw, show j + 1 < 2 ^ w by omega])
    set s2 := setR s1 180 (j + 1)
    obtain ⟨st', c', hr', hc', h1, h2, h3, h4, h5⟩ := ih (j + 1) s2 (by omega)
      (fun r hr0 => by simp only [s2, s1, setR]; rw [Function.update_of_ne hr0]; exact hr r hr0)
      (by simp [s2, setR]) (by simp [s2, s1, setR, hm])
      (by
        simp only [s2, s1, setR, hrm]
        funext a
        simp only [Function.update_apply, rcp]
        by_cases ha : a = Dst + j
        · subst ha; rw [ite_eq_left rfl, ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right ha]; split_ifs <;> first | rfl | omega)
      (by simp [s2, s1, setR, hp])
    have hg : (Expr.bin .lt (.reg 180) (.reg 191)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h180, hr 191 (by omega), h191, hj, hw]
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', ?_, h1, h2, h3, h4, h5⟩
    simp only [Expr.size, RExpr.size] at hc' ⊢
    have : (k + 1) * 20 = k * 20 + 20 := by ring
    omega

/-! ### The record builder -/

/-- The occurrence records: `(1, mem[E + 3s], mem[E + 3s + 2], s)`. -/
def vOcc : ℕ → Expr
  | 0 => .const 1
  | 1 => .load (.bin .add (.reg 23) (.bin .mul (.const 3) (.reg 180)))
  | 2 => .load (.bin .add (.bin .add (.reg 23) (.bin .mul (.const 3) (.reg 180))) (.const 2))
  | _ => .reg 180

/-- The initial-tree records: `(0, mem[TL + t], 2D, t)`. -/
def vTree : ℕ → Expr
  | 0 => .const 0
  | 1 => .load (.bin .add (.reg 190) (.reg 180))
  | 2 => .bin .add (.reg 102) (.reg 102)
  | _ => .reg 180

/-- The occurrence record values. -/
def gOcc (M : ℕ → ℕ) (E : ℕ) (j f : ℕ) : ℕ :=
  if f = 0 then 1 else if f = 1 then M (E + 3 * j) else if f = 2 then M (E + 3 * j + 2) else j

/-- The initial-tree record values. -/
def gTree (M : ℕ → ℕ) (TL D : ℕ) (j f : ℕ) : ℕ :=
  if f = 0 then 0 else if f = 1 then M (TL + j) else if f = 2 then 2 * D else j

/-- **The record builder.** -/
def buildProg : Stmt :=
  .seq (.assign 185 (.reg 103)) <| .seq (.assign 180 (.const 0)) <| .seq (blkLoop 25 vOcc) <|
  .seq (.assign 185 (.bin .add (.reg 103) (.bin .mul (.const 4) (.reg 25)))) <|
  .seq (.assign 180 (.const 0)) <| .seq (blkLoop 191 vTree) <|
  .seq (.assign 186 (.bin .add (.reg 24) (.reg 25))) <| .seq (.assign 180 (.const 0)) <|
  .seq rcLoop (.assign 100 (.bin .add (.reg 25) (.reg 191)))

/-- The registers the builder writes. -/
def ScrB (r : ℕ) : Prop := r = 100 ∨ r = 180 ∨ r = 182 ∨ r = 185 ∨ r = 186

set_option maxHeartbeats 1600000 in
/-- **The record builder, run.** -/
theorem buildProg_run {E No R AR D TL T KA : ℕ} (hw : 1 < 2 ^ w) (st : State)
    (h23 : st.regs 23 = E) (h25 : st.regs 25 = No) (h103 : st.regs 103 = R)
    (h24 : st.regs 24 = AR) (h102 : st.regs 102 = D) (h190 : st.regs 190 = TL)
    (h191 : st.regs 191 = T) (h192 : st.regs 192 = KA)
    (hE : E + 3 * No ≤ R) (hTL : TL + T ≤ R) (hR : R + 4 * (No + T) + 4 < 2 ^ w)
    (hD : 2 * D < 2 ^ w) (hA : AR + No + T < 2 ^ w) (hK : KA + T < 2 ^ w)
    (hdis : KA + T ≤ AR + No ∨ AR + No + T ≤ KA) :
    ∃ st' c, Run w p buildProg st ω st' c ∧ c ≤ 100 * (No + T) + 60 ∧
      st'.mem = blk (blk st.mem R No (gOcc st.mem E)) (R + 4 * No) T (gTree st.mem TL D) ∧
      st'.rmem = rcp st.rmem (AR + No) KA T ∧
      st'.regs 100 = No + T ∧ (∀ r, ¬ ScrB r → st'.regs r = st.regs r) ∧ st'.pos = st.pos := by
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  -- stage 1
  have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 185) (st := st) (e := .reg 103) (v := R)
    (by simp [Expr.eval, h103])
  set s1 := setR st 185 R
  have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 180) (st := s1) (e := .const 0) (v := 0)
    (by simp [Expr.eval, hw0])
  set s2 := setR s1 180 0
  have g2 : ∀ r, r ≠ 180 → r ≠ 185 → s2.regs r = st.regs r := fun r a b => by
    simp [s2, s1, setR, Function.update_of_ne a, Function.update_of_ne b]
  obtain ⟨s3, c3, q3, hc3, hI3⟩ := blkLoop_run (p := p) (ω := ω) (bnd := 25) (B := R) (K := No)
    (S := 8) (v := vOcc) (g := gOcc st.mem E) hw (by omega) s2
    (by rw [g2 25 (by omega) (by omega), h25]) (by simp [s2, s1, setR]) (by omega) (by omega)
    (fun f hf => by
      rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with h | h | h | h <;>
        subst h <;> simp [vOcc, Expr.size])
    (fun s j f hf hr hc hj hm => by
      have r23 : s.regs 23 = E := by rw [hr 23 (by omega) (by omega), g2 23 (by omega) (by omega), h23]
      have m2 : s2.mem = st.mem := by simp [s2, s1, setR]
      rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with h | h | h | h <;> subst h
      · simp [vOcc, gOcc, Expr.eval, hw]
      · simp [vOcc, gOcc, Expr.eval, BinOp.eval, r23, hc, show (3 : ℕ) < 2 ^ w by omega,
          show 3 * j < 2 ^ w by omega, show E + 3 * j < 2 ^ w by omega]
        rw [hm _ (by omega), m2]
      · simp [vOcc, gOcc, Expr.eval, BinOp.eval, r23, hc, show (3 : ℕ) < 2 ^ w by omega,
          show 3 * j < 2 ^ w by omega, show E + 3 * j < 2 ^ w by omega,
          show (2 : ℕ) < 2 ^ w by omega, show E + 3 * j + 2 < 2 ^ w by omega]
        rw [hm _ (by omega), m2]
      · simp [vOcc, gOcc, Expr.eval, hc])
    No 0 s2 (by omega) ⟨fun _ _ _ => rfl, by simp [s2, setR], by rw [blk_zero], rfl, rfl⟩
  have M3 : s3.mem = blk st.mem R No (gOcc st.mem E) := by
    rw [hI3.mem]; simp [s2, s1, setR]
  have g3 : ∀ r, r ≠ 180 → r ≠ 182 → r ≠ 185 → s3.regs r = st.regs r := fun r a b c => by
    rw [hI3.regs r a b, g2 r a c]
  -- stage 2
  have q4 := run_assign (w := w) (p := p) (ω := ω) (r := 185) (st := s3)
    (e := .bin .add (.reg 103) (.bin .mul (.const 4) (.reg 25))) (v := R + 4 * No)
    (by simp [Expr.eval, BinOp.eval, g3 103 (by omega) (by omega) (by omega), h103,
      g3 25 (by omega) (by omega) (by omega), h25, show (4 : ℕ) < 2 ^ w by omega,
      show 4 * No < 2 ^ w by omega, show R + 4 * No < 2 ^ w by omega])
  set s4 := setR s3 185 (R + 4 * No)
  have q5 := run_assign (w := w) (p := p) (ω := ω) (r := 180) (st := s4) (e := .const 0) (v := 0)
    (by simp [Expr.eval, hw0])
  set s5 := setR s4 180 0
  have g5 : ∀ r, r ≠ 180 → r ≠ 182 → r ≠ 185 → s5.regs r = st.regs r := fun r a b c => by
    simp only [s5, s4, setR]; rw [Function.update_of_ne a, Function.update_of_ne c]
    exact g3 r a b c
  obtain ⟨s6, c6, q6, hc6, hI6⟩ := blkLoop_run (p := p) (ω := ω) (bnd := 191) (B := R + 4 * No)
    (K := T) (S := 8) (v := vTree) (g := gTree st.mem TL D) hw (by omega) s5
    (by rw [g5 191 (by omega) (by omega) (by omega), h191]) (by simp [s5, s4, setR]) (by omega)
    (by omega)
    (fun f hf => by
      rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with h | h | h | h <;>
        subst h <;> simp [vTree, Expr.size])
    (fun s j f hf hr hc hj hm => by
      have r190 : s.regs 190 = TL := by
        rw [hr 190 (by omega) (by omega), g5 190 (by omega) (by omega) (by omega), h190]
      have r102 : s.regs 102 = D := by
        rw [hr 102 (by omega) (by omega), g5 102 (by omega) (by omega) (by omega), h102]
      have m5 : s5.mem = blk st.mem R No (gOcc st.mem E) := by simp [s5, s4, setR, M3]
      rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with h | h | h | h <;> subst h
      · simp [vTree, gTree, Expr.eval, hw0]
      · simp [vTree, gTree, Expr.eval, BinOp.eval, r190, hc, show TL + j < 2 ^ w by omega]
        rw [hm _ (by omega), m5, blk_out _ _ _ _ (by omega)]
      · simp [vTree, gTree, Expr.eval, BinOp.eval, r102, show D + D < 2 ^ w by omega]; ring
      · simp [vTree, gTree, Expr.eval, hc])
    T 0 s5 (by omega) ⟨fun _ _ _ => rfl, by simp [s5, setR], by rw [blk_zero], rfl, rfl⟩
  have M6 : s6.mem = blk (blk st.mem R No (gOcc st.mem E)) (R + 4 * No) T (gTree st.mem TL D) := by
    rw [hI6.mem]; simp [s5, s4, setR, M3]
  have g6 : ∀ r, r ≠ 180 → r ≠ 182 → r ≠ 185 → s6.regs r = st.regs r := fun r a b c => by
    rw [hI6.regs r a b, g5 r a b c]
  have rm6 : s6.rmem = st.rmem := by
    rw [hI6.rmem]; simp [s5, s4, setR, hI3.rmem, s2, s1]
  have p6 : s6.pos = st.pos := by
    rw [hI6.pos]; simp [s5, s4, setR, hI3.pos, s2, s1]
  -- stage 3
  have q7 := run_assign (w := w) (p := p) (ω := ω) (r := 186) (st := s6)
    (e := .bin .add (.reg 24) (.reg 25)) (v := AR + No)
    (by simp [Expr.eval, BinOp.eval, g6 24 (by omega) (by omega) (by omega), h24,
      g6 25 (by omega) (by omega) (by omega), h25, show AR + No < 2 ^ w by omega])
  set s7 := setR s6 186 (AR + No)
  have q8 := run_assign (w := w) (p := p) (ω := ω) (r := 180) (st := s7) (e := .const 0) (v := 0)
    (by simp [Expr.eval, hw0])
  set s8 := setR s7 180 0
  obtain ⟨s9, c9, q9, hc9, hr9, h9, hm9, hrm9, hp9⟩ := rcLoop_run (p := p) (ω := ω) (Dst := AR + No)
    (Src := KA) (T := T) hw (by omega) hK (by omega) s8
    (by simp only [s8, s7, setR]; rw [Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), g6 191 (by omega) (by omega) (by omega), h191])
    (by simp [s8, s7, setR]) (by
      simp only [s8, s7, setR]; rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), g6 192 (by omega) (by omega) (by omega), h192])
    T 0 s8 (by omega) (fun _ _ => rfl) (by simp [s8, setR]) rfl (by rw [rcp_zero]) rfl
  have g9 : ∀ r, ¬ ScrB r → s9.regs r = st.regs r := fun r hr => by
    unfold ScrB at hr
    rw [hr9 r (by omega)]; simp only [s8, s7, setR]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact g6 r (by omega) (by omega) (by omega)
  -- stage 4
  have q10 := run_assign (w := w) (p := p) (ω := ω) (r := 100) (st := s9)
    (e := .bin .add (.reg 25) (.reg 191)) (v := No + T)
    (by simp [Expr.eval, BinOp.eval, g9 25 (by unfold ScrB; omega), h25,
      g9 191 (by unfold ScrB; omega), h191, show No + T < 2 ^ w by omega])
  refine ⟨_, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq (q9.seq q10)))))))),
    ?_, ?_, ?_, by simp [setR], fun r hr => ?_, ?_⟩
  · simp only [Expr.size] at hc3 hc6 hc9 ⊢
    nlinarith
  · simp only [setR]; rw [hm9]; simp [s8, s7, setR, M6]
  · simp only [setR]; rw [hrm9]; simp [s8, s7, setR, rm6]
  · simp only [setR]; rw [Function.update_of_ne (by unfold ScrB at hr; omega)]; exact g9 r hr
  · simp only [setR]; rw [hp9]; simp [s8, s7, setR, p6]

end

end ExactMinCut.Section08.RoundedCall

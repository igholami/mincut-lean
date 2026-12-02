import Mathlib
import ExactMinCut.Section10.LevelStepErr

/-!
# The level's horizon as data: selector, horizon index, counting pass

The faithful level theorem uses the horizon `M = jx (τ, x)`, the index of the last batch time
`≤ x`, which depends on the drawn tree times. This file provides the pieces to make `M` data.

* **Selector** (`selStop`, `outMap_selStop`, `run_selStop`): `selStop R f N` is a chain of `cond`s
  on register `R`. Its output map equals that of `f (regs R)` whenever `regs R ≤ N < 2^w`, and its
  run costs at most `4N` more. So the verified stopping level with constant horizon `J` can be run
  for a data-dependent `J ≤ N` without re-verification. Uses `runS_cond`, `outMap_cond`.
* **Horizon index** (`idx_iff`): if the batch times `b` are strictly increasing, the merge's grid
  index `z j` satisfies `gIdx (z j − 1) ≤ b j < gIdx (z j)`, and batch `J` is the grid point
  `gIdx zx`, then `z j ≤ zx ↔ j < J`. So `J = jx (gIdx zx)` is the number of steps with grid
  index `≤ zx`. `encZ_add`, `encZ_lt_succ_iff`: grid codes compare as grid indices.
  `pSt_sum`: `z₀ + g₀ + j ≤ z_j + g_j` (each pointer step advances), which bounds `jx` by
  `(zx − z₀) + m + 1`. `card_filter_lt`.
* **Counting pass** (`cntProg`, `cnt_loop`, `cnt_run`): a word-only loop counting the codes
  `< Cz` among the first `N` entries of the code table, with registers and memory frames and
  cost `≤ 20N + 25`.
-/

namespace ExactMinCut.Section10.LevelHorizon

open MeasureTheory ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram
open ExactMinCut.Section10.DepthRun
open scoped ENNReal

noncomputable section

/-! ## Choosing a statement by a register value -/

section Select

variable {w : ℕ} {p : Program}

lemma runS_cond {e : Expr} {s t : Stmt} {st : State} {ω : ℕ → Bool} {v : ℕ}
    (he : e.eval w st = some v) :
    runS w p (.cond e s t) st ω =
      (runS w p (if v = 0 then t else s) st ω).map fun r => (r.1, r.2.1, e.size + r.2.2 + 1) := by
  rcases hr : runS w p (if v = 0 then t else s) st ω with _ | ⟨o, st', c⟩
  · simp only [Option.map_none]
    by_contra hc
    obtain ⟨r, hr'⟩ := Option.ne_none_iff_exists'.1 hc
    obtain ⟨n, hn⟩ := exec_of_runS hr'
    rcases n with _ | n
    · simp [exec] at hn
    · rw [exec_cond_eq] at hn
      simp only [he] at hn
      rcases hb : exec w p ω n (if v = 0 then t else s) st with _ | r'
      · rw [hb] at hn; simp at hn
      · rw [runS_of_exec hb] at hr; cases hr
  · obtain ⟨n, hn⟩ := exec_of_runS hr
    simp only [Option.map_some]
    exact runS_of_exec (n := n + 1) (by rw [exec_cond_eq]; simp [he, hn])

lemma outMap_cond {β : Type} {e : Expr} {s t : Stmt} {st : State} {f : State → β}
    {ω : ℕ → Bool} {v : ℕ} (he : e.eval w st = some v) :
    outMap w p (.cond e s t) st f ω = outMap w p (if v = 0 then t else s) st f ω := by
  unfold outMap
  rw [runS_cond (p := p) (ω := ω) he]
  rcases runS w p (if v = 0 then t else s) st ω with _ | ⟨o, st', c⟩
  · rfl
  · cases o <;> rfl

/-- **The selector.** `selStop R f N` runs `f M` where `M = regs R ≤ N`. -/
def selStop (R : ℕ) (f : ℕ → Stmt) : ℕ → Stmt
  | 0 => f 0
  | n + 1 => .cond (.bin .eq (.reg R) (.const (n + 1))) (f (n + 1)) (selStop R f n)

lemma eq_eval {R c : ℕ} {st : State} (h1 : 1 < 2 ^ w) (hc : c < 2 ^ w) :
    (Expr.bin .eq (.reg R) (.const c)).eval w st = some (if st.regs R = c then 1 else 0) := by
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  by_cases h : st.regs R = c <;> simp [Expr.eval, BinOp.eval, hc, h, h1, h0]

/-- The selector's output is that of the selected statement. -/
theorem outMap_selStop {β : Type} {R : ℕ} {f : ℕ → Stmt} {st : State} {g : State → β}
    {ω : ℕ → Bool} (h1 : 1 < 2 ^ w) :
    ∀ N, N < 2 ^ w → st.regs R ≤ N →
      outMap w p (selStop R f N) st g ω = outMap w p (f (st.regs R)) st g ω
  | 0, _, hM => by
    have : st.regs R = 0 := by omega
    simp [selStop, this]
  | N + 1, hN, hM => by
    simp only [selStop]
    rw [outMap_cond (eq_eval h1 hN)]
    by_cases h : st.regs R = N + 1
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact outMap_selStop h1 N (by omega) (by omega)

/-- The selector's run, with cost `≤ c + 4N`. -/
theorem run_selStop {R : ℕ} {f : ℕ → Stmt} {st st' : State} {ω : ℕ → Bool} {c : ℕ}
    (h1 : 1 < 2 ^ w) :
    ∀ N, N < 2 ^ w → st.regs R ≤ N → Run w p (f (st.regs R)) st ω st' c →
      ∃ c', Run w p (selStop R f N) st ω st' c' ∧ c' ≤ c + 4 * N
  | 0, _, hM, hr => by
    have : st.regs R = 0 := by omega
    exact ⟨c, by simpa [selStop, this] using hr, by omega⟩
  | N + 1, hN, hM, hr => by
    simp only [selStop]
    by_cases h : st.regs R = N + 1
    · refine ⟨_, Run.cond (eq_eval h1 hN) (by simp only [h, ↓reduceIte, one_ne_zero]; rw [← h]; exact hr), ?_⟩
      simp [Expr.size]; omega
    · obtain ⟨c', hr', hc'⟩ := run_selStop h1 N (by omega) (by omega) hr
      refine ⟨_, Run.cond (eq_eval h1 hN) (by simp only [h, ↓reduceIte]; exact hr'), ?_⟩
      simp [Expr.size]; omega

end Select


/-! ## The horizon index from the merge's grid codes -/

section Horizon

open ExactMinCut.Section09 ExactMinCut.Section09.CompSched ExactMinCut.Section10.LevelMerge
open ExactMinCut.Section10.LevelMerge2 (encZ)

lemma encZ_add {D E0 : ℕ} (hD : 1 ≤ D) {z : ℤ} (hz : 0 ≤ (E0 : ℤ) + z / D) :
    ∀ n : ℕ, encZ D E0 (z + n) = encZ D E0 z + n
  | 0 => by simp
  | n + 1 => by
    have hzn : 0 ≤ (E0 : ℤ) + (z + n) / D := by
      have : z / (D : ℤ) ≤ (z + n) / D := Int.ediv_le_ediv (by omega) (by omega)
      omega
    rw [show z + ((n + 1 : ℕ) : ℤ) = (z + n) + 1 by push_cast; ring,
      LevelTables8.encZ_succ hD _ hzn, encZ_add hD hz n]
    ring

/-- Grid codes compare as the grid indices. -/
lemma encZ_lt_succ_iff {D E0 : ℕ} (hD : 1 ≤ D) {z z' : ℤ} (hz : 0 ≤ (E0 : ℤ) + z / D)
    (hz' : 0 ≤ (E0 : ℤ) + z' / D) :
    encZ D E0 z < encZ D E0 z' + 1 ↔ z ≤ z' := by
  constructor
  · intro h
    by_contra hlt
    have e := encZ_add (E0 := E0) hD hz' (z - z').toNat
    rw [show z' + ((z - z').toNat : ℤ) = z by omega] at e
    have : 1 ≤ (z - z').toNat := by omega
    omega
  · intro h
    have e := encZ_add (E0 := E0) hD hz (z' - z).toNat
    rw [show z + ((z' - z).toNat : ℤ) = z' by omega] at e
    omega

/-- **The horizon index.** If the batch times `b` are strictly increasing, the grid index `z j`
of step `j` satisfies `gIdx (z j − 1) ≤ b j < gIdx (z j)`, and batch `J` is the grid point
`gIdx zx`, then `z j ≤ zx ↔ j < J`. -/
lemma idx_iff {D : ℕ} (hD : 1 ≤ D) {b : ℕ → ℝ} {z : ℕ → ℤ} (hb : StrictMono b)
    (hz : ∀ j, gIdx 1 D (z j - 1) ≤ b j ∧ b j < gIdx 1 D (z j)) {zx : ℤ} {J : ℕ}
    (hJ : b J = gIdx 1 D zx) (j : ℕ) : z j ≤ zx ↔ j < J := by
  have hmono := gIdx_strictMono one_pos hD
  constructor
  · intro h
    have : b j < b J := by rw [hJ]; exact lt_of_lt_of_le (hz j).2 (hmono.monotone h)
    exact hb.lt_iff_lt.1 this
  · intro h
    by_contra hgt
    have h1 : gIdx 1 D zx ≤ gIdx 1 D (z j - 1) := hmono.monotone (by omega)
    have h2 : b J ≤ b j := by rw [hJ]; exact h1.trans (hz j).1
    exact absurd (hb.lt_iff_lt.2 h) (not_lt.2 h2)

/-- Each pointer step advances the grid index or the group pointer. -/
lemma pSt_sum {D : ℕ} {L : List ℝ} {z₀ : ℤ} {g₀ : ℕ} (j : ℕ) :
    z₀ + g₀ + j ≤ (pSt 1 D L z₀ g₀ j).1 + (pSt 1 D L z₀ g₀ j).2 := by
  induction j with
  | zero => simp [pSt]
  | succ j ih =>
    show z₀ + g₀ + ((j + 1 : ℕ) : ℤ) ≤ (pStep 1 D L (pSt 1 D L z₀ g₀ j)).1 +
      ((pStep 1 D L (pSt 1 D L z₀ g₀ j)).2 : ℤ)
    unfold pStep
    push_cast
    split_ifs <;> simp <;> omega

/-- The count of indices `j ≤ N` below `J` is `J` when `J ≤ N + 1`. -/
lemma card_filter_lt {J N : ℕ} (h : J ≤ N + 1) :
    ((Finset.range (N + 1)).filter (fun j => j < J)).card = J := by
  have : (Finset.range (N + 1)).filter (fun j => j < J) = Finset.range J := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

end Horizon


/-! ## Counting the codes below the horizon on the machine -/

section Count

variable {w : ℕ} {p : Program}

open ExactMinCut.Section09.ProcessProgram (setL setRegs)

/-- One code: `cnt += [code_j < Cz]`, `j += 1` (registers `230 = j`, `231 = N`, `232 = ZT`,
`233 = Cz`, `234 = cnt`). -/
def cntBody : Stmt :=
  .seq (.assign 234 (.bin .add (.reg 234)
    (.bin .lt (.load (.bin .add (.reg 232) (.reg 230))) (.reg 233))))
    (.assign 230 (.bin .add (.reg 230) (.const 1)))

def cntLoop : Stmt := .loop (.bin .lt (.reg 230) (.reg 231)) cntBody

def cntRegs (N ZT Cz : ℕ) : List (ℕ × ℕ) := [(230, 0), (231, N), (232, ZT), (233, Cz), (234, 0)]

/-- **The counting pass**: the number of codes `code_j < Cz` among `j < N`, in register `234`. -/
def cntProg (N ZT Cz : ℕ) : Stmt := .seq (setL (cntRegs N ZT Cz)) cntLoop

/-- The count after `j` codes. -/
def cntOf (cz : ℕ → ℕ) (Cz j : ℕ) : ℕ := ((Finset.range j).filter (fun i => cz i < Cz)).card

lemma cntOf_succ (cz : ℕ → ℕ) (Cz j : ℕ) :
    cntOf cz Cz (j + 1) = cntOf cz Cz j + if cz j < Cz then 1 else 0 := by
  unfold cntOf
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma cntOf_le (cz : ℕ → ℕ) (Cz j : ℕ) : cntOf cz Cz j ≤ j :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem cnt_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {N ZT Cz : ℕ} {cz : ℕ → ℕ}
    (hZ : ZT + N < 2 ^ w) :
    ∀ (n j : ℕ) (st : State), j + n = N → st.regs 230 = j → st.regs 231 = N →
      st.regs 232 = ZT → st.regs 233 = Cz → st.regs 234 = cntOf cz Cz j →
      (∀ i, i < N → st.mem (ZT + i) = cz i) →
      ∃ st' c, Run w p cntLoop st ω st' c ∧ st'.regs 234 = cntOf cz Cz N ∧
        (∀ r, r ≠ 230 → r ≠ 234 → st'.regs r = st.regs r) ∧
        st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 20 * n + 4 := by
  have h1 := pow_pos_one hw
  intro n
  induction n with
  | zero =>
    intro j st hj h230 h231 _ _ h234 _
    have hjN : j = N := by omega
    subst hjN
    have hg : (Expr.bin .lt (.reg 230) (.reg 231)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, h230, h231]
    exact ⟨st, _, Run.loop_exit hg, h234, fun _ _ _ => rfl, rfl, rfl, rfl, by simp [Expr.size]⟩
  | succ n ih =>
    intro j st hj h230 h231 h232 h233 h234 hmem
    have hjN : j < N := by omega
    have hcl := cntOf_le cz Cz j
    set v : ℕ := cntOf cz Cz j + if cz j < Cz then 1 else 0 with hv
    have hvw : v < 2 ^ w := by
      have : v ≤ j + 1 := by simp only [hv]; split_ifs <;> omega
      omega
    set s1 : State := { st with regs := Function.update st.regs 234 v } with hs1
    have q1 : Run w p (.assign 234 (.bin .add (.reg 234)
        (.bin .lt (.load (.bin .add (.reg 232) (.reg 230))) (.reg 233)))) st ω s1 9 := by
      have := Run.assign (w := w) (p := p) (r := 234) (ω := ω) (st := st)
        (e := .bin .add (.reg 234) (.bin .lt (.load (.bin .add (.reg 232) (.reg 230))) (.reg 233)))
        (v := v) (by
          have hlt : (if cz j < Cz then 1 else 0 : ℕ) < 2 ^ w := by split_ifs <;> omega
          simp only [Expr.eval, BinOp.eval, h234, h232, h230, h233, hmem j hjN,
            show ZT + j < 2 ^ w by omega, ↓reduceIte, Option.map_some, hlt]
          simp only [hv] at hvw
          simp only [hvw, ↓reduceIte, hv])
      simpa [Expr.size] using this
    set s2 : State := { s1 with regs := Function.update s1.regs 230 (j + 1) } with hs2
    have q2 : Run w p (.assign 230 (.bin .add (.reg 230) (.const 1))) s1 ω s2 4 := by
      have := Run.assign (w := w) (p := p) (r := 230) (ω := ω) (st := s1)
        (e := .bin .add (.reg 230) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, s1, h230, h1, show j + 1 < 2 ^ w by omega])
      simpa [Expr.size] using this
    have hg : (Expr.bin .lt (.reg 230) (.reg 231)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h230, h231, hjN, h1]
    obtain ⟨st', c', hr', h234', hreg', hm', hrm', hp', hc'⟩ :=
      ih (j + 1) s2 (by omega) (by simp [s2]) (by simp [s2, s1, h231])
        (by simp [s2, s1, h232]) (by simp [s2, s1, h233])
        (by simp [s2, s1, cntOf_succ, hv]) (fun i hi => by simp [s2, s1, hmem i hi])
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', h234', fun r a b => ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [hreg' r a b]; simp [s2, s1, Function.update_of_ne a, Function.update_of_ne b]
    · rw [hm']
    · rw [hrm']
    · rw [hp']
    · simp only [Expr.size] at hc' ⊢; omega

theorem cnt_run (hw : 1 ≤ w) {ω : ℕ → Bool} {N ZT Cz : ℕ} {cz : ℕ → ℕ} (st : State)
    (hZ : ZT + N < 2 ^ w) (hCz : Cz < 2 ^ w) (hmem : ∀ i, i < N → st.mem (ZT + i) = cz i) :
    ∃ st' c, Run w p (cntProg N ZT Cz) st ω st' c ∧ st'.regs 234 = cntOf cz Cz N ∧
      (∀ r, r ∉ [230, 231, 232, 233, 234] → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 20 * N + 25 := by
  have q1 := ExactMinCut.Section10.LevelChain.setL_run (w := w) (p := p) (ω := ω)
    (cntRegs N ZT Cz) st (by
      intro x hx; simp only [cntRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s1 : State := { st with regs := setRegs st.regs (cntRegs N ZT Cz) } with hs1
  obtain ⟨st', c, q2, h234, hreg, hm, hrm, hp, hc⟩ :=
    cnt_loop (p := p) (ω := ω) (N := N) (ZT := ZT) (Cz := Cz) (cz := cz) hw hZ N 0 s1 (by omega)
      (by simp [s1, cntRegs, setRegs]) (by simp [s1, cntRegs, setRegs])
      (by simp [s1, cntRegs, setRegs]) (by simp [s1, cntRegs, setRegs])
      (by simp [s1, cntRegs, setRegs, cntOf]) (fun i hi => by simp [s1, hmem i hi])
  refine ⟨st', _, q1.seq q2, h234, fun r hr => ?_, hm, hrm, hp, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    rw [hreg r hr.1 hr.2.2.2.2]
    simp [s1, setRegs, cntRegs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
      Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
      Function.update_of_ne hr.2.2.2.2]
  · simp only [cntRegs, List.length_cons, List.length_nil]; omega

end Count

end

end ExactMinCut.Section10.LevelHorizon

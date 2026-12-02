import Mathlib
import ExactMinCut.Section08.RoundedOrderStep

/-!
# §8.3 ordering of the events by a bottom-up merge sort, `O(N log N)` comparisons

Paper reference: §8.3 ("Two physical times are compared by comparing the stored registers
`k₁A₂` and `k₂A₁`. Initial-tree edges precede ordinary occurrences at the same time, and the
identifiers resolve the remaining ties.").

**Main result (`msortProg_run`).** The merge sort `msortProg` (`RoundedOrderStep`) leaves, for
every `r < N`, the record `pos key N r` (the record at sorted position `r` under the paper's total
key `keyM`) at `OA + r`: exactly the layout of the quadratic ranking sort
`RecoverSort.sortProg_run`. Its cost is at most

  `msortCost N = ⌈log₂ N⌉ (370 N + 40) + 16 N + 20`,

that is `O(N log N)` instead of `N (204 N + 30) + 7`. It writes word memory only in `[OA, OA + N)`
and the scratch buffer `[AL, AL + N)`, the registers `130–139` and `170–177`, and no real memory.

Structure: `blkBody_run` (one aligned block: two `min`s and `mLoop`), `blkLoop_run` (one pass over
all blocks, invariant `partW_step`), `copyLoop_run`, `initLoop_run`, `passLoop_run` (the width
doubles; `⌈log₂ N⌉` passes, `sortedW_pos` at the end).
-/

namespace ExactMinCut.Section08.RoundedOrder

open ExactMinCut.Model ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame ExactMinCut.Section08.RecoverSort

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma hw1_of (hw : 3 ≤ w) : 1 < 2 ^ w :=
  calc 1 < 2 ^ 3 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw

/-! ## One block -/

set_option maxHeartbeats 1600000 in
theorem blkBody_run (hw : 3 ≤ w) {N D R TB OA AL : ℕ} (hL : MLay w N D R TB OA AL)
    {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ} {S : ℕ → ℕ} {W c : ℕ} {st : State}
    (hR : MRegs st N D R TB OA AL) (hin : SortIn st N D R TB kd ed kk cp A)
    (hS : ∀ s < N, st.mem (OA + s) = S s) (hsw : SortedW (keyM kd ed kk cp A) W N S)
    (hWN : W < N) (h171 : st.regs 171 = W) (h172 : st.regs 172 = c * (2 * W))
    (hlo : c * (2 * W) < N) :
    ∃ st' cc, Run w p blkBody st ω st' cc ∧
      cc ≤ (min (c * (2 * W) + 2 * W) N - c * (2 * W)) * 266 + 70 ∧
      st'.regs 172 = min (c * (2 * W) + 2 * W) N ∧
      BSorted (keyM kd ed kk cp A) (fun s => st'.mem (AL + s)) (c * (2 * W))
        (min (c * (2 * W) + 2 * W) N) ∧
      (∀ a, (a < AL + c * (2 * W) ∨ AL + min (c * (2 * W) + 2 * W) N ≤ a) →
        st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧
      (∀ r, (r < 130 ∨ 139 < r) → (r < 172 ∨ 177 < r) → st'.regs r = st.regs r) := by
  have hw1 := hw1_of hw
  have h6 := six_N hL; have hO := hL.hO
  have h100 : st.regs 100 = N := hR.cmp.r100
  set lo := c * (2 * W)
  set mid := min (lo + W) N
  set hi := min (lo + 2 * W) N
  obtain ⟨hbL, hbR⟩ := sortedW_split (key := keyM kd ed kk cp A) (c := c) hsw
  rw [show c * (2 * W) + (W + W) = lo + 2 * W by ring] at hbR
  have e1 : (minE (.bin .add (.reg 172) (.reg 171)) (.reg 100)).eval w st = some mid :=
    minE_eval (w := w) (addE_eval (w := w) h172 h171 (by omega)) (regE_eval (w := w) h100)
      (by omega)
  have q1 := run_assign (p := p) (ω := ω) (r := 173) e1
  set s1 := setR st 173 mid
  have e2 : (minE (.bin .add (.reg 172) (.bin .add (.reg 171) (.reg 171))) (.reg 100)).eval w s1 =
      some hi := by
    have ea : (Expr.bin .add (.reg 172) (.bin .add (.reg 171) (.reg 171))).eval w s1 =
        some (lo + 2 * W) := by
      simp [s1, setR, Expr.eval, BinOp.eval, h171, h172, show W + W < 2 ^ w by omega,
        show lo + (W + W) < 2 ^ w by omega]
      ring
    exact minE_eval (w := w) ea (regE_eval (w := w) (by simp [s1, setR, h100])) (by omega)
  have q2 := run_assign (p := p) (ω := ω) (r := 174) e2
  set s2 := setR s1 174 hi
  have q3 := run_assign (p := p) (ω := ω) (r := 175) (st := s2)
    (regE_eval (w := w) (show s2.regs 172 = lo by simp [s2, s1, setR, h172]))
  set s3 := setR s2 175 lo
  have q4 := run_assign (p := p) (ω := ω) (r := 176) (st := s3)
    (regE_eval (w := w) (show s3.regs 173 = mid by simp [s3, s2, s1, setR]))
  set s4 := setR s3 176 mid
  have q5 := run_assign (p := p) (ω := ω) (r := 177) (st := s4)
    (regE_eval (w := w) (show s4.regs 172 = lo by simp [s4, s3, s2, s1, setR, h172]))
  set s5 := setR s4 177 lo
  have hr5 : ∀ r, (r < 173 ∨ 177 < r) → s5.regs r = st.regs r := fun r hr => by
    simp [s5, s4, s3, s2, s1, setR, Function.update_of_ne (show r ≠ 173 by omega),
      Function.update_of_ne (show r ≠ 174 by omega), Function.update_of_ne (show r ≠ 175 by omega),
      Function.update_of_ne (show r ≠ 176 by omega), Function.update_of_ne (show r ≠ 177 by omega)]
  have hm5 : s5.mem = st.mem := rfl
  have hlm : lo ≤ mid := le_min (by omega) hlo.le
  have hmh : mid ≤ hi := min_le_min_right N (by omega)
  have hhN : hi ≤ N := min_le_right _ _
  obtain ⟨s6, c6, q6, hc6, hbs, hfr6, hrm6, hrg6⟩ := mLoop_run (p := p) (ω := ω) hw hL hhN hbL hbR
    (hi - lo) lo mid s5 (by omega) (mRegs_of hR (fun r hr => hr5 r (by omega)))
    (sortIn_of hin rfl rfl) (fun s hs => by rw [hm5]; exact hS s hs)
    (by simp [s5, s4, s3, s2, s1, setR, mid, lo]) (by simp [s5, s4, s3, s2, setR])
    (by simp [s5, s4, s3, setR]) (by simp [s5, s4, setR]) (by simp [s5, setR]; omega)
    (minv_init S _ hlm hmh)
  have q7 := run_assign (p := p) (ω := ω) (r := 172) (st := s6)
    (regE_eval (w := w) (show s6.regs 174 = hi by
      rw [hrg6 174 (by omega) (by omega) (by omega) (by omega)]; simp [s5, s4, s3, s2, setR]))
  refine ⟨_, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7))))), ?_, by simp [setR],
    hbs, fun a ha => by simp only [setR]; rw [hfr6 a ha]; rfl, by simp only [setR]; rw [hrm6]; rfl,
    fun r h1 h2 => ?_⟩
  · simp only [Expr.size, minE] at hc6 ⊢
    have : (hi - lo) * 266 + 4 + 66 ≤ (hi - lo) * 266 + 70 := by omega
    omega
  · simp only [setR]
    rw [Function.update_of_ne (by omega), hrg6 r h1 (by omega) (by omega) (by omega),
      hr5 r (by omega)]

/-! ## One pass over all blocks -/

set_option maxHeartbeats 1600000 in
theorem blkLoop_run (hw : 3 ≤ w) {N D R TB OA AL : ℕ} (hL : MLay w N D R TB OA AL)
    {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ} {S : ℕ → ℕ} {W : ℕ}
    (hsw : SortedW (keyM kd ed kk cp A) W N S) (hW : 0 < W) (hWN : W < N) :
    ∀ (k lo : ℕ) (st : State), N - lo ≤ k → lo ≤ N → (lo < N → ∃ c, lo = c * (2 * W)) →
      MRegs st N D R TB OA AL → SortIn st N D R TB kd ed kk cp A →
      (∀ s < N, st.mem (OA + s) = S s) → st.regs 171 = W → st.regs 172 = lo →
      (∀ t < lo, SW (keyM kd ed kk cp A) (2 * W) N (fun s => st.mem (AL + s)) t) →
      ∃ st' cc, Run w p blkLoop st ω st' cc ∧ cc ≤ (N - lo) * 340 + 4 ∧
        SortedW (keyM kd ed kk cp A) (2 * W) N (fun s => st'.mem (AL + s)) ∧
        (∀ a, (a < AL + lo ∨ AL + N ≤ a) → st'.mem a = st.mem a) ∧ st'.rmem = st.rmem ∧
        (∀ r, (r < 130 ∨ 139 < r) → (r < 172 ∨ 177 < r) → st'.regs r = st.regs r) := by
  have hw1 := hw1_of hw
  have hO := hL.hO; have hRO := hL.hR
  intro k
  induction k with
  | zero =>
    intro lo st hk hlo _ hR _ _ _ h172 hpart
    have hlN : lo = N := by omega
    refine ⟨st, _, Run.loop_exit (by rw [ltR_eval (w := w) hw1 h172 hR.cmp.r100,
      ind_eq_zero (by omega)]), by simp [Expr.size], fun t ht => hpart t (by omega),
      fun _ _ => rfl, rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro lo st hk hlo hc hR hin hS h171 h172 hpart
    rcases Nat.eq_or_lt_of_le hlo with hlN | hlN
    · refine ⟨st, _, Run.loop_exit (by rw [ltR_eval (w := w) hw1 h172 hR.cmp.r100,
        ind_eq_zero (by omega)]), by simp [Expr.size], fun t ht => hpart t (by omega),
        fun _ _ => rfl, rfl, fun _ _ _ => rfl⟩
    obtain ⟨c, hcl⟩ := hc hlN
    clear hc
    subst hcl
    obtain ⟨s1, c1, q1, hc1, h172', hbs, hfr1, hrm1, hrg1⟩ := blkBody_run (p := p) (ω := ω) hw hL
      hR hin hS hsw hWN h171 h172 hlN
    generalize hhi_def : min (c * (2 * W) + 2 * W) N = hi at h172' hbs hfr1 hc1
    have hhi : c * (2 * W) < hi := by rw [← hhi_def]; exact lt_min (by omega) hlN
    have hhiN : hi ≤ N := by rw [← hhi_def]; exact min_le_right _ _
    have hlow : ∀ a, a < AL + c * (2 * W) → s1.mem a = st.mem a := fun a ha => hfr1 a (Or.inl ha)
    obtain ⟨st', c', hr, hc', hsw', hfr', hrm', hrg'⟩ := ih hi s1 (by omega) hhiN
      (fun h => ⟨c + 1, by
        have : hi = c * (2 * W) + 2 * W := by
          rcases le_total (c * (2 * W) + 2 * W) N with e | e
          · rw [← hhi_def, min_eq_left e]
          · rw [← hhi_def, min_eq_right e] at h; omega
        rw [this]; ring⟩)
      (mRegs_of hR (fun r hr => hrg1 r (Or.inl (by omega)) (Or.inl (by omega))))
      (sortIn_low hin hRO (fun a ha => hlow a (by omega)) hrm1)
      (fun s hs => by rw [hlow _ (by omega)]; exact hS s hs)
      (by rw [hrg1 171 (by omega) (by omega)]; exact h171) h172'
      (by
        have := partW_step (key := keyM kd ed kk cp A) (V := 2 * W) (N := N) (c := c)
          (M := fun s => st.mem (AL + s)) (M' := fun s => s1.mem (AL + s))
          (fun t ht => hpart t ht) (fun t ht => hlow _ (by omega)) (by rw [hhi_def]; exact hbs)
        rw [hhi_def] at this; exact this)
    have g : (Expr.bin .lt (.reg 172) (.reg 100)).eval w st = some 1 := by
      rw [ltR_eval (w := w) hw1 h172 hR.cmp.r100]; simp [ind, hlN]
    refine ⟨st', _, Run.loop_iter g one_ne_zero q1 hr, ?_, hsw', fun a ha => ?_,
      by rw [hrm', hrm1], fun r h1 h2 => by rw [hrg' r h1 h2, hrg1 r h1 h2]⟩
    · simp only [Expr.size] at hc' ⊢
      have e : N - c * (2 * W) = (hi - c * (2 * W)) + (N - hi) := by
        rw [Nat.add_comm]; exact (Nat.sub_add_sub_cancel hhiN hhi.le).symm
      rw [e]
      have : 1 ≤ hi - c * (2 * W) := Nat.sub_pos_of_lt hhi
      nlinarith
    · rw [hfr' a (by omega), hfr1 a (by omega)]

/-! ## Copy back and initial layout -/

theorem copyLoop_run (hw1 : 1 < 2 ^ w) {N OA AL : ℕ} (hO : OA + N ≤ AL) (hA : AL + N < 2 ^ w) :
    ∀ (k x : ℕ) (st : State), x + k = N → st.regs 170 = x → st.regs 100 = N →
      st.regs 106 = OA → st.regs 107 = AL →
      ∃ st' c, Run w p copyLoop st ω st' c ∧ c ≤ k * 17 + 4 ∧
        (∀ s, x ≤ s → s < N → st'.mem (OA + s) = st.mem (AL + s)) ∧
        (∀ a, (a < OA + x ∨ OA + N ≤ a) → st'.mem a = st.mem a) ∧ st'.rmem = st.rmem ∧
        (∀ r, r ≠ 170 → st'.regs r = st.regs r) := by
  intro k
  induction k with
  | zero =>
    intro x st hk h170 h100 _ _
    refine ⟨st, _, Run.loop_exit (by rw [ltR_eval (w := w) hw1 h170 h100,
      ind_eq_zero (by omega)]), by simp [Expr.size], fun s hs hs' => by omega,
      fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro x st hk h170 h100 h106 h107
    have q1 := run_store (p := p) (ω := ω) (a := .bin .add (.reg 106) (.reg 170))
      (e := ldE 107 170) (st := st) (addE_eval (w := w) h106 h170 (by omega))
      (ldE_eval (w := w) h107 h170 (by omega))
    set s1 := wM st (OA + x) (st.mem (AL + x))
    have q2 := incR_run (w := w) (p := p) (ω := ω) (st := s1) (r := 170) (x := x)
      (by simp [s1, wM, h170]) (by omega)
    set s2 := setR s1 170 (x + 1)
    have hr2 : ∀ r, r ≠ 170 → s2.regs r = st.regs r := fun r h => by
      simp [s2, s1, setR, wM, Function.update_of_ne h]
    obtain ⟨st', c', hr, hc', hcp, hfr, hrm', hrg'⟩ := ih (x + 1) s2 (by omega)
      (by simp [s2, setR]) (by rw [hr2 100 (by omega), h100]) (by rw [hr2 106 (by omega), h106])
      (by rw [hr2 107 (by omega), h107])
    have g : (Expr.bin .lt (.reg 170) (.reg 100)).eval w st = some 1 := by
      rw [ltR_eval (w := w) hw1 h170 h100]; simp [ind, show x < N by omega]
    have hm2 : s2.mem = Function.update st.mem (OA + x) (st.mem (AL + x)) := rfl
    refine ⟨st', _, Run.loop_iter g one_ne_zero (q1.seq q2) hr, ?_, fun s hs hs' => ?_,
      fun a ha => ?_, by rw [hrm']; rfl, fun r h => by rw [hrg' r h, hr2 r h]⟩
    · simp only [Expr.size, ldE] at hc' ⊢; nlinarith
    · rcases Nat.eq_or_lt_of_le hs with e | e
      · subst e
        rw [hfr _ (Or.inl (by omega)), hm2, Function.update_self]
      · rw [hcp s (by omega) hs', hm2, Function.update_of_ne (by omega)]
    · rw [hfr a (by omega), hm2, Function.update_of_ne (by omega)]

theorem initLoop_run (hw1 : 1 < 2 ^ w) {N OA : ℕ} (hO : OA + N < 2 ^ w) :
    ∀ (k x : ℕ) (st : State), x + k = N → st.regs 170 = x → st.regs 100 = N →
      st.regs 106 = OA →
      ∃ st' c, Run w p initLoop st ω st' c ∧ c ≤ k * 14 + 4 ∧
        (∀ s, x ≤ s → s < N → st'.mem (OA + s) = s) ∧
        (∀ a, (a < OA + x ∨ OA + N ≤ a) → st'.mem a = st.mem a) ∧ st'.rmem = st.rmem ∧
        (∀ r, r ≠ 170 → st'.regs r = st.regs r) := by
  intro k
  induction k with
  | zero =>
    intro x st hk h170 h100 _
    refine ⟨st, _, Run.loop_exit (by rw [ltR_eval (w := w) hw1 h170 h100,
      ind_eq_zero (by omega)]), by simp [Expr.size], fun s hs hs' => by omega,
      fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro x st hk h170 h100 h106
    have q1 := run_store (p := p) (ω := ω) (a := .bin .add (.reg 106) (.reg 170))
      (e := .reg 170) (st := st) (addE_eval (w := w) h106 h170 (by omega))
      (regE_eval (w := w) h170)
    set s1 := wM st (OA + x) x
    have q2 := incR_run (w := w) (p := p) (ω := ω) (st := s1) (r := 170) (x := x)
      (by simp [s1, wM, h170]) (by omega)
    set s2 := setR s1 170 (x + 1)
    have hr2 : ∀ r, r ≠ 170 → s2.regs r = st.regs r := fun r h => by
      simp [s2, s1, setR, wM, Function.update_of_ne h]
    obtain ⟨st', c', hr, hc', hcp, hfr, hrm', hrg'⟩ := ih (x + 1) s2 (by omega)
      (by simp [s2, setR]) (by rw [hr2 100 (by omega), h100]) (by rw [hr2 106 (by omega), h106])
    have g : (Expr.bin .lt (.reg 170) (.reg 100)).eval w st = some 1 := by
      rw [ltR_eval (w := w) hw1 h170 h100]; simp [ind, show x < N by omega]
    have hm2 : s2.mem = Function.update st.mem (OA + x) x := rfl
    refine ⟨st', _, Run.loop_iter g one_ne_zero (q1.seq q2) hr, ?_, fun s hs hs' => ?_,
      fun a ha => ?_, by rw [hrm']; rfl, fun r h => by rw [hrg' r h, hr2 r h]⟩
    · simp only [Expr.size] at hc' ⊢; nlinarith
    · rcases Nat.eq_or_lt_of_le hs with e | e
      · subst e
        rw [hfr _ (Or.inl (by omega)), hm2, Function.update_self]
      · exact hcp s (by omega) hs'
    · rw [hfr a (by omega), hm2, Function.update_of_ne (by omega)]

/-! ## The passes -/

set_option maxHeartbeats 1600000 in
theorem passLoop_run (hw : 3 ≤ w) {N D R TB OA AL : ℕ} (hL : MLay w N D R TB OA AL)
    {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ} :
    ∀ (k W : ℕ) (st : State), N ≤ 2 ^ k * W → 0 < W → MRegs st N D R TB OA AL →
      SortIn st N D R TB kd ed kk cp A → st.regs 171 = W →
      SortedW (keyM kd ed kk cp A) W N (fun s => st.mem (OA + s)) →
      ∃ st' c, Run w p passLoop st ω st' c ∧ c ≤ k * (370 * N + 40) + 4 ∧
        (∀ t < N, st'.mem (OA + t) = pos (keyM kd ed kk cp A) N t) ∧
        (∀ a, (a < OA ∨ OA + N ≤ a) → (a < AL ∨ AL + N ≤ a) → st'.mem a = st.mem a) ∧
        st'.rmem = st.rmem ∧
        (∀ r, (r < 130 ∨ 139 < r) → (r < 170 ∨ 177 < r) → st'.regs r = st.regs r) := by
  have hw1 := hw1_of hw
  have h6 := six_N hL; have hO := hL.hO; have hA := hL.hA; have hRO := hL.hR
  have hkey : Function.Injective (keyM kd ed kk cp A) := keyR_inj (qOf kk A) kd ed cp
  have hexit : ∀ (W : ℕ) (st : State), N ≤ W → MRegs st N D R TB OA AL → st.regs 171 = W →
      SortedW (keyM kd ed kk cp A) W N (fun s => st.mem (OA + s)) →
      ∃ st' c, Run w p passLoop st ω st' c ∧ c ≤ 4 ∧
        (∀ t < N, st'.mem (OA + t) = pos (keyM kd ed kk cp A) N t) ∧
        (∀ a, (a < OA ∨ OA + N ≤ a) → (a < AL ∨ AL + N ≤ a) → st'.mem a = st.mem a) ∧
        st'.rmem = st.rmem ∧
        (∀ r, (r < 130 ∨ 139 < r) → (r < 170 ∨ 177 < r) → st'.regs r = st.regs r) :=
    fun W st hNW hR h171 hsw => ⟨st, _, Run.loop_exit (by
      rw [ltR_eval (w := w) hw1 h171 hR.cmp.r100, ind_eq_zero (by omega)]), by simp [Expr.size],
      sortedW_pos hkey hsw hNW, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl⟩
  intro k
  induction k with
  | zero =>
    intro W st hk _ hR _ h171 hsw
    obtain ⟨st', c, h1, h2, h3, h4, h5, h6⟩ := hexit W st (by simpa using hk) hR h171 hsw
    exact ⟨st', c, h1, by omega, h3, h4, h5, h6⟩
  | succ k ih =>
    intro W st hk hW hR hin h171 hsw
    rcases le_or_gt N W with hNW | hWN
    · obtain ⟨st', c, h1, h2, h3, h4, h5, h6⟩ := hexit W st hNW hR h171 hsw
      exact ⟨st', c, h1, by omega, h3, h4, h5, h6⟩
    have h100 := hR.cmp.r100
    -- 1. lo ← 0
    have q1 := run_assign (p := p) (ω := ω) (r := 172) (st := st)
      (constE_eval (w := w) (k := 0) (by omega))
    set s1 := setR st 172 0
    have hr1 : ∀ r, r ≠ 172 → s1.regs r = st.regs r := fun r h => by
      simp [s1, setR, Function.update_of_ne h]
    -- 2. all blocks
    obtain ⟨s2, c2, q2, hc2, hsw2, hfr2, hrm2, hrg2⟩ := blkLoop_run (p := p) (ω := ω)
      (S := fun s => st.mem (OA + s)) hw hL hsw hW hWN N 0 s1 (by omega) (by omega)
      (fun _ => ⟨0, by ring⟩) (mRegs_of hR (fun r hr => hr1 r (by omega))) (sortIn_of hin rfl rfl)
      (fun s _ => rfl) (by rw [hr1 171 (by omega), h171]) (by simp [s1, setR])
      (fun t ht => by omega)
    have hr2 : ∀ r, (r < 130 ∨ 139 < r) → (r < 172 ∨ 177 < r) → s2.regs r = st.regs r :=
      fun r h1 h2 => by rw [hrg2 r h1 h2, hr1 r (by omega)]
    -- 3. counter ← 0
    have q3 := run_assign (p := p) (ω := ω) (r := 170) (st := s2)
      (constE_eval (w := w) (k := 0) (by omega))
    set s3 := setR s2 170 0
    have hr3 : ∀ r, (r < 130 ∨ 139 < r) → (r < 170 ∨ 177 < r) → s3.regs r = st.regs r :=
      fun r h1 h2 => by
        simp only [s3, setR]; rw [Function.update_of_ne (by omega)]; exact hr2 r h1 (by omega)
    -- 4. copy back
    have r3a : s3.regs 100 = N := by rw [hr3 100 (by omega) (by omega), h100]
    have r3b : s3.regs 106 = OA := by rw [hr3 106 (by omega) (by omega)]; exact hR.r106
    have r3c : s3.regs 107 = AL := by rw [hr3 107 (by omega) (by omega)]; exact hR.r107
    have r3d : s3.regs 170 = 0 := by simp [s3, setR]
    obtain ⟨s4, c4, q4, hc4, hcp, hfr4, hrm4, hrg4⟩ := copyLoop_run (w := w) (p := p) (ω := ω)
      hw1 hO hA N 0 s3 (by omega) r3d r3a r3b r3c
    -- 5. W ← 2W
    have r171 : s4.regs 171 = W := by
      rw [hrg4 171 (by omega)]; simp only [s3, setR]
      rw [Function.update_of_ne (by omega), hrg2 171 (by omega) (by omega), hr1 171 (by omega),
        h171]
    have q5 := run_assign (p := p) (ω := ω) (r := 171) (st := s4)
      (addE_eval (w := w) r171 r171 (by omega))
    set s5 := setR s4 171 (W + W)
    have hr5 : ∀ r, (r < 130 ∨ 139 < r) → (r < 170 ∨ 177 < r) → s5.regs r = st.regs r :=
      fun r h1 h2 => by
        simp only [s5, setR]; rw [Function.update_of_ne (by omega), hrg4 r (by omega)]
        exact hr3 r h1 h2
    have hm5 : ∀ a, (a < OA ∨ OA + N ≤ a) → (a < AL ∨ AL + N ≤ a) → s5.mem a = st.mem a :=
      fun a h1 h2 => by
        show s4.mem a = st.mem a
        rw [hfr4 a (by omega)]
        show s2.mem a = st.mem a
        rw [hfr2 a (by omega)]; rfl
    obtain ⟨st', c', hr, hc', hout, hfr', hrm', hrg'⟩ := ih (W + W) s5
      (by rw [pow_succ] at hk; nlinarith) (by omega)
      (mRegs_of hR (fun r hr => hr5 r (Or.inl hr) (by omega)))
      (sortIn_low hin hRO (fun a ha => hm5 a (Or.inl ha) (Or.inl (by omega)))
        (by show s4.rmem = st.rmem; rw [hrm4]; show s2.rmem = st.rmem; rw [hrm2]; rfl))
      (by simp [s5, setR])
      (sortedW_congr (by rw [show W + W = 2 * W by ring]; exact hsw2)
        (fun t ht => by show s4.mem (OA + t) = s2.mem (AL + t); rw [hcp t (by omega) ht]; rfl))
    have g : (Expr.bin .lt (.reg 171) (.reg 100)).eval w st = some 1 := by
      rw [ltR_eval (w := w) hw1 h171 h100]; simp [ind, hWN]
    have hbody : Run w p passBody st ω s5 _ := q1.seq (q2.seq (q3.seq (q4.seq q5)))
    refine ⟨st', _, Run.loop_iter g one_ne_zero hbody hr, ?_, hout,
      fun a h1 h2 => by rw [hfr' a h1 h2, hm5 a h1 h2],
      by rw [hrm']; show s4.rmem = st.rmem; rw [hrm4]; show s2.rmem = st.rmem; rw [hrm2]; rfl,
      fun r h1 h2 => by rw [hrg' r h1 h2, hr5 r h1 h2]⟩
    simp only [Expr.size] at hc2 hc4 hc' ⊢
    have : (k + 1) * (370 * N + 40) = k * (370 * N + 40) + (370 * N + 40) := by ring
    have : (N - 0) * 340 = N * 340 := by simp
    nlinarith

/-! ## The merge sort -/

set_option maxHeartbeats 1600000 in
/-- **The merge sort, run.** Afterwards `OA + r` holds `pos key N r` for every `r < N` (the
layout of `RecoverSort.sortProg_run`); cost `≤ msortCost N = ⌈log₂ N⌉ (370 N + 40) + 16 N + 20`;
word memory outside `[OA, OA + N) ∪ [AL, AL + N)`, real memory, and the registers outside
`130–139`, `170–177` are unchanged. -/
theorem msortProg_run (hw : 3 ≤ w) {N D R TB OA AL : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ}
    (hL : MLay w N D R TB OA AL) (st : State) (hR : MRegs st N D R TB OA AL)
    (hin : SortIn st N D R TB kd ed kk cp A) :
    ∃ st' c, Run w p msortProg st ω st' c ∧ c ≤ msortCost N ∧
      (∀ r < N, st'.mem (OA + r) = pos (keyM kd ed kk cp A) N r) ∧
      (∀ a, (a < OA ∨ OA + N ≤ a) → (a < AL ∨ AL + N ≤ a) → st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧
      (∀ r, (r < 130 ∨ 139 < r) → (r < 170 ∨ 177 < r) → st'.regs r = st.regs r) := by
  have hw1 := hw1_of hw
  have h6 := six_N hL; have hO := hL.hO; have hA := hL.hA; have hRO := hL.hR
  have q0 := run_assign (p := p) (ω := ω) (r := 170) (st := st)
    (constE_eval (w := w) (k := 0) (by omega))
  set s0 := setR st 170 0
  have hr0 : ∀ r, r ≠ 170 → s0.regs r = st.regs r := fun r h => by
    simp [s0, setR, Function.update_of_ne h]
  obtain ⟨s1, c1, q1, hc1, hid, hfr1, hrm1, hrg1⟩ := initLoop_run (p := p) (ω := ω) hw1
    (show OA + N < 2 ^ w by omega) N 0 s0 (by omega) (by simp [s0, setR])
    (by rw [hr0 100 (by omega)]; exact hR.cmp.r100) (by rw [hr0 106 (by omega)]; exact hR.r106)
  have q2 := run_assign (p := p) (ω := ω) (r := 171) (st := s1)
    (constE_eval (w := w) (k := 1) hw1)
  set s2 := setR s1 171 1
  have hr2 : ∀ r, r ≠ 170 → r ≠ 171 → s2.regs r = st.regs r := fun r h h' => by
    simp only [s2, setR]; rw [Function.update_of_ne h', hrg1 r h, hr0 r h]
  have hm2 : ∀ a, (a < OA ∨ OA + N ≤ a) → s2.mem a = st.mem a := fun a h => by
    show s1.mem a = st.mem a; rw [hfr1 a (by omega)]; rfl
  obtain ⟨st', c', hr, hc', hout, hfr', hrm', hrg'⟩ := passLoop_run (p := p) (ω := ω) hw hL
    (kd := kd) (ed := ed) (kk := kk) (cp := cp) (A := A) (Nat.clog 2 N) 1 s2
    (by simpa using Nat.le_pow_clog (by norm_num : 1 < 2) N) (by omega)
    (mRegs_of hR (fun r hr => hr2 r (by omega) (by omega)))
    (sortIn_low hin hRO (fun a ha => hm2 a (Or.inl ha))
      (by show s1.rmem = st.rmem; rw [hrm1]; rfl))
    (by simp [s2, setR])
    (sortedW_congr (sortedW_one N) (fun t ht => by
      show s1.mem (OA + t) = t; exact hid t (by omega) ht))
  refine ⟨st', _, q0.seq (q1.seq (q2.seq hr)), ?_, hout,
    fun a h1 h2 => by rw [hfr' a h1 h2, hm2 a h1],
    by rw [hrm']; show s1.rmem = st.rmem; rw [hrm1]; rfl,
    fun r h1 h2 => by rw [hrg' r h1 h2, hr2 r (by omega) (by omega)]⟩
  unfold msortCost
  simp only [Expr.size] at hc1 hc' ⊢
  nlinarith

end

end ExactMinCut.Section08.RoundedOrder

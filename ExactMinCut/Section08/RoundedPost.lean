import Mathlib
import ExactMinCut.Model.Programs.LinLCA.Basic
import ExactMinCut.Section08.RoundedOrderCore

/-!
# §8.3 after the selection: the prefix of `B_I` as an edge-flag array

Paper reference: §8.3, after Lemma 8.4: "Choose an index `I` uniformly and independently after
finding this boundary. Let `F` be the prefix of `B_I` through the complete selected physical
time." (Algorithm "Recursive tree construction", step 4.)

After `RoundedCall.coreProgL` the selection flags of every pass are at `AC + iN + r`
(`r` a sorted position), the sorted order at `OA + r`, the records' edges at `R + 4j + 1`, and the
selected prefix length `selP` in register `160`. This file gives the extraction:

* `extractProg` (registers `60 = I`, `100 = N`, `103 = R`, `106 = OA`, `108 = AC`, `160 = sel`,
  `196 = m`, `197 = OUT`; scratch `200, 201`):
  1. clear `[OUT, OUT + m)`;
  2. for each sorted position `r < sel`, if the flag of pass `I` at `r` is set, write `1` at
     `OUT + edge(record at OA + r)`.
* `extract_run` (generic): the output array is the indicator of
  `{e | ∃ r < sel, flag r ∧ edge (ps r) = e}`; memory outside `[OUT, OUT + m)` unchanged; registers
  other than `200, 201` unchanged; no coin flips; cost `≤ 14 m + 30 sel + 30`.
* `extract_forest`: with the flags of `RecoverMath.accP` this array is **the indicator of the
  prefix forest `forest G I (pre evS sel)`** (`RecoverMath.forest_pre`), i.e. `F`.
-/

namespace ExactMinCut.Section08.RoundedPost

open ExactMinCut.Model ExactMinCut.Model.Programs.LinLCA ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.Recover ExactMinCut.Section08.RecoverSort
  ExactMinCut.Section08.RecoverPass Classical

noncomputable section

/-! ### The program -/

/-- Clear one output cell. -/
def zeroBody : Stmt :=
  .seq (.store (.bin .add (.reg 197) (.reg 200)) (.const 0))
    (.assign 200 (.bin .add (.reg 200) (.const 1)))

/-- Clear `[OUT, OUT + m)`. -/
def zeroLoop : Stmt := .loop (.bin .lt (.reg 200) (.reg 196)) zeroBody

/-- The address of the edge field of the record at sorted position `r` (register `200`). -/
def edAddr : Expr :=
  .bin .add (.reg 103)
    (.bin .add (.bin .mul (.const 4) (.load (.bin .add (.reg 106) (.reg 200)))) (.const 1))

/-- One sorted position: if the flag is set, mark the edge. -/
def scanBody : Stmt :=
  .seq (.cond (.load (.bin .add (.reg 201) (.reg 200)))
      (.store (.bin .add (.reg 197) (.load edAddr)) (.const 1)) .nop)
    (.assign 200 (.bin .add (.reg 200) (.const 1)))

/-- Scan the selected prefix. -/
def scanLoop : Stmt := .loop (.bin .lt (.reg 200) (.reg 160)) scanBody

/-- **The extraction of the prefix of `B_I`.** -/
def extractProg : Stmt :=
  .seq (.assign 200 (.const 0)) <|
  .seq zeroLoop <|
  .seq (.seq (.assign 201 (.bin .add (.reg 108) (.bin .mul (.reg 60) (.reg 100))))
    (.assign 200 (.const 0))) scanLoop

/-! ### The run -/

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The input of the extraction. -/
structure ExIn (st : State) (m N i sel AC OA R OUT : ℕ) (S : ℕ → Prop) (ps ed : ℕ → ℕ) :
    Prop where
  r60 : st.regs 60 = i
  r100 : st.regs 100 = N
  r103 : st.regs 103 = R
  r106 : st.regs 106 = OA
  r108 : st.regs 108 = AC
  r160 : st.regs 160 = sel
  r196 : st.regs 196 = m
  r197 : st.regs 197 = OUT
  flag : ∀ r < sel, st.mem (AC + i * N + r) = ind (S r)
  ord : ∀ r < sel, st.mem (OA + r) = ps r ∧ ps r < N
  edge : ∀ j < N, st.mem (R + (4 * j + 1)) = ed j ∧ ed j < m
  hsel : sel ≤ N
  hAC : AC + i * N + sel ≤ OUT
  hOA : OA + N ≤ OUT
  hR : R + 4 * N ≤ OUT
  hw : OUT + m + 2 < 2 ^ w
  h4 : 4 < 2 ^ w

/-- The marked set after the first `r` positions. -/
def Mk (S : ℕ → Prop) (ps ed : ℕ → ℕ) (r e : ℕ) : Prop := ∃ s < r, S s ∧ ed (ps s) = e

lemma ind_lt_two (P : Prop) [Decidable P] : ind P < 2 := by unfold ind; split_ifs <;> omega

lemma w_ne_zero (h : 2 < 2 ^ w) : w ≠ 0 := by rintro rfl; simp at h

/-- One clearing step. -/
lemma zeroBody_run {s : State} {OUT m : ℕ} (h197 : s.regs 197 = OUT) (hlt : s.regs 200 < m)
    (hw : OUT + m + 2 < 2 ^ w) :
    ∃ s' c, Run w p ω zeroBody s s' c ∧ s'.regs 200 = s.regs 200 + 1 ∧
      (∀ x, x ≠ 200 → s'.regs x = s.regs x) ∧
      s'.mem = Function.update s.mem (OUT + s.regs 200) 0 ∧ s'.pos = s.pos ∧
      s'.rmem = s.rmem ∧ c ≤ 10 := by
  have hw0 := w_ne_zero (w := w) (by omega)
  obtain ⟨s', c, q, ⟨b1, b2, b3, b4, b5⟩, hc⟩ := wp_run (w := w) (p := p) (ω := ω) zeroBody
    (fun s' => s'.regs 200 = s.regs 200 + 1 ∧ (∀ x, x ≠ 200 → s'.regs x = s.regs x) ∧
      s'.mem = Function.update s.mem (OUT + s.regs 200) 0 ∧ s'.pos = s.pos ∧
      s'.rmem = s.rmem) s
    (by
      simp [zeroBody, wp, Function.update_apply, BinOp.eval, h197, hw0]
      exact ⟨by omega, by omega, fun x h1 h2 => absurd h2 h1⟩)
  exact ⟨s', c, q, b1, b2, b3, b4, b5, by simp [zeroBody, scost, Expr.size] at hc; omega⟩

/-- One scan step. -/
lemma scanBody_run {s : State} {S : ℕ → Prop} {r OUT R OA AC i N e j : ℕ} (h4 : 4 < 2 ^ w)
    (a201 : s.regs 201 = AC + i * N) (hr : s.regs 200 = r) (g197 : s.regs 197 = OUT)
    (g103 : s.regs 103 = R) (g106 : s.regs 106 = OA)
    (hfr : s.mem (AC + i * N + r) = ind (S r)) (hor : s.mem (OA + r) = j)
    (hedm : s.mem (R + (4 * j + 1)) = e) (hb1 : AC + i * N + r < 2 ^ w)
    (hb2 : OA + r < 2 ^ w) (hb3 : R + (4 * j + 1) < 2 ^ w) (hb4 : OUT + e < 2 ^ w)
    (hb5 : r + 1 < 2 ^ w) :
    ∃ s' c, Run w p ω scanBody s s' c ∧ s'.regs 200 = r + 1 ∧
      (∀ x, x ≠ 200 → s'.regs x = s.regs x) ∧
      s'.mem = (if S r then Function.update s.mem (OUT + e) 1 else s.mem) ∧
      s'.pos = s.pos ∧ s'.rmem = s.rmem ∧ c ≤ 26 := by
  have hw0 := w_ne_zero (w := w) (by omega)
  obtain ⟨s', c, q, ⟨b1, b2, b3, b4, b5⟩, hc⟩ := wp_run (w := w) (p := p) (ω := ω) scanBody
    (fun s' => s'.regs 200 = r + 1 ∧ (∀ x, x ≠ 200 → s'.regs x = s.regs x) ∧
      s'.mem = (if S r then Function.update s.mem (OUT + e) 1 else s.mem) ∧
      s'.pos = s.pos ∧ s'.rmem = s.rmem) s
    (by
      simp [scanBody, wp, edAddr, BinOp.eval, a201, g197, g103, g106, hr, hfr, hor, hedm, hw0]
      refine ⟨hb1, fun hS => ?_, fun hS => ?_⟩
      · have hSr : S r := by by_contra hc; simp [ind, hc] at hS
        refine ⟨⟨⟨⟨⟨h4, hb2, by omega⟩, by omega⟩, hb3⟩, hb4⟩, hb5,
          fun x hx => Function.update_of_ne hx _ _, fun h => absurd hSr h⟩
      · have hSr : ¬ S r := by intro hc; simp [ind, hc] at hS
        exact ⟨hb5, fun x hx => Function.update_of_ne hx _ _, fun h => absurd h hSr⟩)
  exact ⟨s', c, q, b1, b2, b3, b4, b5, by simp [scanBody, scost, Expr.size, edAddr] at hc; omega⟩

lemma lt_eval {s : State} {a b v : ℕ} (hw2 : 2 < 2 ^ w)
    (hb : s.regs b = v) :
    (Expr.bin .lt (.reg a) (.reg b)).eval w s = some (if s.regs a < v then 1 else 0) := by
  rw [eval_of_fits _ (by simp [BinOp.eval, hb]; split_ifs <;> omega)]
  simp [BinOp.eval, hb]

set_option maxHeartbeats 1600000 in
/-- **The extraction, run.** -/
theorem extract_run {m N i sel AC OA R OUT : ℕ} {S : ℕ → Prop} {ps ed : ℕ → ℕ} (st0 : State)
    (h : ExIn (w := w) st0 m N i sel AC OA R OUT S ps ed) :
    ∃ st' c, Run w p ω extractProg st0 st' c ∧
      (∀ e < m, st'.mem (OUT + e) = ind (Mk S ps ed sel e)) ∧
      (∀ a, (a < OUT ∨ OUT + m ≤ a) → st'.mem a = st0.mem a) ∧
      (∀ x, x ≠ 200 → x ≠ 201 → st'.regs x = st0.regs x) ∧
      st'.pos = st0.pos ∧ st'.rmem = st0.rmem ∧ c ≤ 14 * m + 30 * sel + 30 := by
  obtain ⟨r60, r100, r103, r106, r108, r160, r196, r197, hfl, hord, hed, hsel, hAC, hOA, hR, hw, h4⟩ := h
  have hw2 : 2 < 2 ^ w := by omega
  have hw0 := w_ne_zero (w := w) hw2
  -- 0. r200 := 0
  obtain ⟨s1, c1, q1, ⟨h1r, h1g, h1m, h1p, h1rm⟩, hc1⟩ := wp_run (w := w) (p := p) (ω := ω)
    (.assign 200 (.const 0))
    (fun s => s.regs 200 = 0 ∧ (∀ x, x ≠ 200 → s.regs x = st0.regs x) ∧ s.mem = st0.mem ∧
      s.pos = st0.pos ∧ s.rmem = st0.rmem) st0
    (by simp [wp, Function.update_apply]; exact fun x h1 h2 => absurd h2 h1)
  -- 1. the clearing loop
  have hz := loop_run (w := w) (p := p) (ω := ω)
    (I := fun s => s.regs 200 ≤ m ∧ (∀ x, x ≠ 200 → s.regs x = st0.regs x) ∧
      (∀ e < s.regs 200, s.mem (OUT + e) = 0) ∧
      (∀ a, (a < OUT ∨ OUT + m ≤ a) → s.mem a = st0.mem a) ∧ s.pos = st0.pos ∧
      s.rmem = st0.rmem)
    (μ := fun s => m - s.regs 200)
    (e := .bin .lt (.reg 200) (.reg 196)) (body := zeroBody) (B := 10) (fun s hs => by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
      have g196 : s.regs 196 = m := by rw [a2 196 (by omega), r196]
      have g197 : s.regs 197 = OUT := by rw [a2 197 (by omega), r197]
      refine ⟨_, lt_eval hw2 g196, fun hv => ?_⟩
      have hlt : s.regs 200 < m := by by_contra hc; simp [hc] at hv
      obtain ⟨s', c, q, b1, b2, b3, b4, b5, hc⟩ := zeroBody_run (p := p) (ω := ω) g197 hlt hw
      refine ⟨s', c, q, ⟨by omega, fun x hx => by rw [b2 x hx, a2 x hx], fun e he => ?_,
        fun a ha => ?_, by rw [b4, a5], by rw [b5, a6]⟩, by simp only [b1]; omega, hc⟩
      · rw [b3, Function.update_apply]
        split_ifs with hh
        · rfl
        · exact a3 e (by omega)
      · rw [b3, Function.update_apply, ite_eq_right_iff.2 (fun h => by omega)]; exact a4 a ha)
  obtain ⟨s2, c2, q2, ⟨i1, i2, i3, i4, i5, i6⟩, he2, hc2⟩ := hz s1
    ⟨by omega, h1g, fun e he => by omega, fun a _ => by rw [h1m], h1p, h1rm⟩
  have g2_200 : s2.regs 200 = m := by
    have g196 : s2.regs 196 = m := by rw [i2 196 (by omega), r196]
    rw [lt_eval hw2 g196] at he2
    split_ifs at he2 with hh
    · simp at he2
    · omega
  -- 2. r201 := AC + i * N; r200 := 0
  have g60 : s2.regs 60 = i := by rw [i2 60 (by omega), r60]
  have g100 : s2.regs 100 = N := by rw [i2 100 (by omega), r100]
  have g108 : s2.regs 108 = AC := by rw [i2 108 (by omega), r108]
  obtain ⟨s3, c3, q3, ⟨j1, j2, j3, j4, j5, j6⟩, hc3⟩ := wp_run (w := w) (p := p) (ω := ω)
    (.seq (.assign 201 (.bin .add (.reg 108) (.bin .mul (.reg 60) (.reg 100))))
      (.assign 200 (.const 0)))
    (fun s => s.regs 200 = 0 ∧ s.regs 201 = AC + i * N ∧
      (∀ x, x ≠ 200 → x ≠ 201 → s.regs x = st0.regs x) ∧ s.mem = s2.mem ∧ s.pos = st0.pos ∧
      s.rmem = st0.rmem) s2
    (by
      simp [wp, Function.update_apply, BinOp.eval, g60, g100, g108]
      refine ⟨⟨by omega, by omega⟩, fun x h1 h2 => ?_, i5, i6⟩
      simp [h1, h2]; exact i2 x h1)
  -- 3. the scan
  have hs := loop_run (w := w) (p := p) (ω := ω)
    (I := fun s => s.regs 200 ≤ sel ∧ s.regs 201 = AC + i * N ∧
      (∀ x, x ≠ 200 → x ≠ 201 → s.regs x = st0.regs x) ∧
      (∀ e < m, s.mem (OUT + e) = ind (Mk S ps ed (s.regs 200) e)) ∧
      (∀ a, (a < OUT ∨ OUT + m ≤ a) → s.mem a = st0.mem a) ∧ s.pos = st0.pos ∧
      s.rmem = st0.rmem)
    (μ := fun s => sel - s.regs 200)
    (e := .bin .lt (.reg 200) (.reg 160)) (body := scanBody) (B := 26) (fun s hs => by
      obtain ⟨a1, a201, a2, a3, a4, a5, a6⟩ := hs
      have g160 : s.regs 160 = sel := by rw [a2 160 (by omega) (by omega), r160]
      have g197 : s.regs 197 = OUT := by rw [a2 197 (by omega) (by omega), r197]
      have g103 : s.regs 103 = R := by rw [a2 103 (by omega) (by omega), r103]
      have g106 : s.regs 106 = OA := by rw [a2 106 (by omega) (by omega), r106]
      refine ⟨_, lt_eval hw2 g160, fun hv => ?_⟩
      have hlt : s.regs 200 < sel := by by_contra hc; simp [hc] at hv
      set r := s.regs 200 with hr
      have hfr : s.mem (AC + i * N + r) = ind (S r) := by
        rw [a4 _ (Or.inl (by omega))]; exact hfl r hlt
      obtain ⟨ho1, ho2⟩ := hord r hlt
      have hor : s.mem (OA + r) = ps r := by rw [a4 _ (Or.inl (by omega))]; exact ho1
      obtain ⟨he1, he2⟩ := hed (ps r) ho2
      have hedm : s.mem (R + (4 * ps r + 1)) = ed (ps r) := by
        rw [a4 _ (Or.inl (by omega))]; exact he1
      obtain ⟨s', c, q, b1, b2, b3, b4, b5, hc⟩ := scanBody_run (p := p) (ω := ω) (S := S) h4
        a201 hr.symm g197 g103 g106 hfr hor hedm (by omega) (by omega) (by omega) (by omega)
        (by omega)
      refine ⟨s', c, q, ⟨by omega, by rw [b2 201 (by omega), a201],
        fun x h1 h2 => by rw [b2 x h1, a2 x h1 h2], fun e he => ?_, fun a ha => ?_,
        by rw [b4, a5], by rw [b5, a6]⟩, by simp only [b1]; omega, hc⟩
      · rw [b1, b3]
        have hMk : Mk S ps ed (r + 1) e ↔ Mk S ps ed r e ∨ (S r ∧ ed (ps r) = e) := by
          constructor
          · rintro ⟨t, ht, h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
            · exact Or.inl ⟨t, ht, h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
          · rintro (⟨t, ht, h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨t, by omega, h1, h2⟩
            · exact ⟨r, by omega, h1, h2⟩
        by_cases hS : S r
        · rw [ite_eq_left_iff.2 (fun h => absurd hS h), Function.update_apply]
          by_cases hee : OUT + e = OUT + ed (ps r)
          · rw [ite_eq_left_iff.2 (fun h => absurd hee h)]
            have : Mk S ps ed (r + 1) e := hMk.2 (Or.inr ⟨hS, by omega⟩)
            simp [ind, this]
          · rw [ite_eq_right_iff.2 (fun h => absurd h hee), a3 e he]
            have : Mk S ps ed (r + 1) e ↔ Mk S ps ed r e := by
              rw [hMk]; constructor
              · rintro (h | ⟨_, h⟩)
                · exact h
                · exact absurd (by rw [h]) hee
              · exact Or.inl
            simp only [ind, this]
        · rw [ite_eq_right_iff.2 (fun h => absurd h hS), a3 e he]
          have : Mk S ps ed (r + 1) e ↔ Mk S ps ed r e := by
            rw [hMk]; constructor
            · rintro (h | ⟨h, _⟩)
              · exact h
              · exact absurd h hS
            · exact Or.inl
          simp only [ind, this]
      · rw [b3]; split_ifs
        · rw [Function.update_apply, ite_eq_right_iff.2 (fun h => by omega)]; exact a4 a ha
        · exact a4 a ha)
  obtain ⟨s4, c4, q4, ⟨k1, k201, k2, k3, k4, k5, k6⟩, he4, hc4⟩ := hs s3
    ⟨by omega, j2, j3, fun e he => by
      rw [j1, j4, i3 e (by omega)]; simp [ind, Mk],
     fun a ha => by rw [j4, i4 a ha], j5, j6⟩
  have g4 : s4.regs 200 = sel := by
    have g160 : s4.regs 160 = sel := by rw [k2 160 (by omega) (by omega), r160]
    rw [lt_eval hw2 g160] at he4
    split_ifs at he4 with hh
    · simp at he4
    · omega
  refine ⟨s4, _, q1.seq (q2.seq (q3.seq q4)), fun e he => by rw [k3 e he, g4], k4, k2, k5, k6, ?_⟩
  simp [scost, Expr.size] at hc1 hc3
  simp only [Expr.size] at hc2 hc4
  have : (m - s1.regs 200) * (10 + (1 + 1 + 1) + 1) ≤ 14 * m := by rw [h1r]; omega
  have : (sel - s3.regs 200) * (26 + (1 + 1 + 1) + 1) ≤ 30 * sel := by rw [j1]; omega
  omega

/-! ### The prefix forest -/

/-- **The extraction writes `F`, the prefix of `B_I` through the selected time.** With the
flags of pass `I` being `accP G I (evS ev ps)` and the record edges `(ev j).edge`, the output array
is the indicator of `forest G I (pre (evS ev ps) sel)`. -/
theorem mk_forest {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (I : ℕ) (ev : ℕ → Event (Fin m))
    (ps : ℕ → ℕ) (sel : ℕ) (e : Fin m) :
    Mk (accP G I (evS ev ps)) ps (RoundedCall.edOf ev) sel e ↔ e ∈ forest G I (pre (evS ev ps) sel) := by
  rw [forest_pre]
  simp only [Mk, Finset.mem_image, Finset.mem_filter, Finset.mem_range, RoundedCall.edOf]
  constructor
  · rintro ⟨s, hs, ha, he⟩
    exact ⟨s, ⟨hs, ha⟩, Fin.ext (by simp [evS]; exact he)⟩
  · rintro ⟨s, ⟨hs, ha⟩, he⟩
    exact ⟨s, hs, ha, by simp [evS] at he; rw [he]⟩

end

end ExactMinCut.Section08.RoundedPost

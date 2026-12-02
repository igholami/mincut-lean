import Mathlib
import ExactMinCut.Section10.LevelTables

/-!
# Level inputs on the machine, part 2: sorting the initial-tree times

The merge of `LevelTables.mergeT` needs the initial-tree times as a sorted list. A tree edge `f`
has time `1024K / d_f` with denominator `d_f = 2^{R_f} c_f > 0` (`LevelTables.tau_run` writes
`d_f`, `timesU_eq_div`). Larger denominator means earlier time, and the paper breaks ties by the
edge identifier. With the tree edges listed as `0, …, k−1` (in increasing identifier order) and
their denominators `d`, "edge `x` comes before edge `y`" is

  `bef d x y :  d y < d x  ∨  (d x = d y ∧ x < y)`.

## Mathematics

* `bef` is a strict total order on `{0, …, k−1}` (`bef_irrefl`, `bef_trans`, `bef_total`).
* `rank d k y = #{x < k | bef d x y}`, the number of edges before `y`.
  `rank_lt`, `rank_lt_rank_iff` (`rank x < rank y ↔ bef x y`), `rank_inj`, `rank_surj`
  (every position `r < k` is the rank of exactly one edge).
* `bef_iff_time`: for positive denominators, `bef d x y ↔ T/d x < T/d y ∨ (T/d x = T/d y ∧ x < y)`
  (`T > 0`), i.e. the order by time with identifier tie-break.

## The machine program (`sortProg`), verified

Ranking sort: for each `i < k` it counts, in an inner loop over `x < k`, the edges before `i`
(one word expression with real comparisons `rlt`/`rle` on the stored denominators), then stores
the identifier of `i` at `OA + rank i`.

`sortProg_run`: it halts, for every bit stream, with `mem (OA + rank i) = id i` for all `i < k`;
word memory outside these positions, real memory and the stream position are unchanged; cost
`≤ (45k + 30)k + 4`. With `rank_surj` and `rank_lt_rank_iff`, the array `OA, …, OA+k−1` is the list
of tree identifiers sorted by time with identifier tie-break (`sortProg_sorted`).

## Not done

* The merge program (two-pointer loop emitting `mergeT`'s batches with `treeCmp` comparisons).
* The per-batch tree lists, slot means and offsets, and the proof that the written tables satisfy
  `levelStop`'s `TabIn`/`SlotIn`/`GenIn`.
-/

namespace ExactMinCut.Section10.LevelTables2

open ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram

noncomputable section

/-! ## The order and the ranks -/

section Order

variable (d : ℕ → ℝ)

/-- Edge `x` comes before edge `y`: larger denominator (earlier time), ties by index. -/
def bef (x y : ℕ) : Prop := d y < d x ∨ (d x = d y ∧ x < y)

instance (x y : ℕ) : Decidable (bef d x y) := Classical.dec _

variable {d}

lemma bef_irrefl (x : ℕ) : ¬ bef d x x := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma bef_trans {x y z : ℕ} (h1 : bef d x y) (h2 : bef d y z) : bef d x z := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (by rw [← e2]; exact h1)
  · exact Or.inl (by rw [e1]; exact h2)
  · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩

lemma bef_total {x y : ℕ} (h : x ≠ y) : bef d x y ∨ bef d y x := by
  rcases lt_trichotomy (d x) (d y) with hl | he | hg
  · exact Or.inr (Or.inl hl)
  · rcases lt_or_gt_of_ne h with hxy | hyx
    · exact Or.inl (Or.inr ⟨he, hxy⟩)
    · exact Or.inr (Or.inr ⟨he.symm, hyx⟩)
  · exact Or.inl (Or.inl hg)

lemma bef_asymm {x y : ℕ} (h : bef d x y) : ¬ bef d y x := fun h' =>
  bef_irrefl x (bef_trans h h')

variable (d)

/-- The number of edges (below `k`) before `y`. -/
def rank (k y : ℕ) : ℕ := ((Finset.range k).filter (fun x => bef d x y)).card

variable {d}

lemma rank_lt {k y : ℕ} (hy : y < k) : rank d k y < k := by
  unfold rank
  have hsub : (Finset.range k).filter (fun x => bef d x y) ⊂ Finset.range k := by
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h (Finset.mem_range.2 hy)
    exact bef_irrefl y (Finset.mem_filter.1 this).2
  simpa using Finset.card_lt_card hsub

lemma rank_lt_of_bef {k x y : ℕ} (hx : x < k) (h : bef d x y) : rank d k x < rank d k y := by
  unfold rank
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · obtain ⟨hzk, hzx⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hzk, bef_trans hzx h⟩
  · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_range.2 hx, h⟩)
    exact bef_irrefl x (Finset.mem_filter.1 this).2

lemma rank_lt_rank_iff {k x y : ℕ} (hx : x < k) (hy : y < k) :
    rank d k x < rank d k y ↔ bef d x y := by
  refine ⟨fun h => ?_, rank_lt_of_bef hx⟩
  by_cases hxy : x = y
  · subst hxy; exact absurd h (lt_irrefl _)
  rcases bef_total (d := d) hxy with h' | h'
  · exact h'
  · exact absurd (rank_lt_of_bef hy h') (not_lt.2 h.le)

lemma rank_inj {k x y : ℕ} (hx : x < k) (hy : y < k) (h : rank d k x = rank d k y) : x = y := by
  by_contra hxy
  rcases bef_total (d := d) hxy with h' | h'
  · exact absurd h (rank_lt_of_bef hx h').ne
  · exact absurd h (rank_lt_of_bef hy h').ne'

/-- Every position below `k` is the rank of an edge below `k`. -/
lemma rank_surj {k r : ℕ} (hr : r < k) : ∃ x, x < k ∧ rank d k x = r := by
  have himg : (Finset.range k).image (rank d k) = Finset.range k := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
      exact Finset.mem_range.2 (rank_lt (Finset.mem_range.1 hx))
    · rw [Finset.card_image_of_injOn (fun x hx y hy h =>
        rank_inj (Finset.mem_range.1 hx) (Finset.mem_range.1 hy) h)]
  have : r ∈ (Finset.range k).image (rank d k) := by rw [himg]; exact Finset.mem_range.2 hr
  obtain ⟨x, hx, hxr⟩ := Finset.mem_image.1 this
  exact ⟨x, Finset.mem_range.1 hx, hxr⟩

/-- With positive denominators, `bef` is the order by time `T / d` with index tie-break. -/
lemma bef_iff_time {T : ℝ} (hT : 0 < T) (hd : ∀ x, 0 < d x) (x y : ℕ) :
    bef d x y ↔ T / d x < T / d y ∨ (T / d x = T / d y ∧ x < y) := by
  have hlt : T / d x < T / d y ↔ d y < d x := div_lt_div_iff_of_pos_left hT (hd x) (hd y)
  have heq : T / d x = T / d y ↔ d x = d y := by
    constructor
    · intro h
      have hx := hd x; have hy := hd y
      field_simp at h
      nlinarith [h]
    · intro h; rw [h]
  rw [hlt, heq]; rfl

end Order

/-! ## The ranking-sort program -/

section Prog

variable {w : ℕ} {p : Program}

/-- The denominator of index `r` (real memory at `DA + r`). -/
def dAt (r : ℕ) : RExpr := .load (.bin .add (.reg 92) (.reg r))

/-- `[x before i]` as a word, with `x` in register 95 and `i` in register 90:
`[d i < d x] + [d x ≤ d i]·[d i ≤ d x]·[x < i]`. -/
def befE : Expr :=
  .bin .add (.rlt (dAt 90) (dAt 95))
    (.bin .mul (.bin .mul (.rle (dAt 95) (dAt 90)) (.rle (dAt 90) (dAt 95)))
      (.bin .lt (.reg 95) (.reg 90)))

/-- Inner body: `cnt += [x before i]; x += 1`. -/
def inBody : Stmt :=
  .seq (.assign 96 (.bin .add (.reg 96) befE)) (.assign 95 (.bin .add (.reg 95) (.const 1)))

/-- Inner guard `x < k`. -/
def inGuard : Expr := .bin .lt (.reg 95) (.reg 91)

/-- Outer body: `x := 0; cnt := 0; inner loop; mem[OA + cnt] := id i; i += 1`. Registers:
`90 = i`, `91 = k`, `92 = DA` (real base of the denominators), `93 = IA` (identifiers),
`94 = OA` (output), `95 = x`, `96 = cnt`. -/
def outBody : Stmt :=
  .seq (.assign 95 (.const 0)) <| .seq (.assign 96 (.const 0)) <|
  .seq (.loop inGuard inBody) <|
  .seq (.store (.bin .add (.reg 94) (.reg 96)) (.load (.bin .add (.reg 93) (.reg 90)))) <|
  .assign 90 (.bin .add (.reg 90) (.const 1))

/-- Outer guard `i < k`. -/
def outGuard : Expr := .bin .lt (.reg 90) (.reg 91)

/-- **The ranking sort.** -/
def sortProg : Stmt := .loop outGuard outBody

/-- The value of `befE`. -/
def befV (d : ℕ → ℝ) (i x : ℕ) : ℕ :=
  (if d i < d x then 1 else 0) +
    ((if d x ≤ d i then 1 else 0) * (if d i ≤ d x then 1 else 0)) * (if x < i then 1 else 0)

lemma befV_eq (d : ℕ → ℝ) (i x : ℕ) : befV d i x = if bef d x i then 1 else 0 := by
  unfold befV bef
  by_cases h1 : d i < d x
  · have h2 : ¬ d x ≤ d i := not_le.2 h1
    simp [h1, h2]
  · by_cases h3 : d x = d i
    · by_cases h4 : x < i
      · simp [h3, h4]
      · simp [h3, h4]
    · have : ¬ (d x ≤ d i ∧ d i ≤ d x) := fun h => h3 (le_antisymm h.1 h.2)
      by_cases h5 : d x ≤ d i
      · have h6 : ¬ d i ≤ d x := fun h6 => this ⟨h5, h6⟩
        simp [h1, h3, h5, h6]
      · simp [h1, h3, h5]

lemma befV_le (d : ℕ → ℝ) (i x : ℕ) : befV d i x ≤ 1 := by
  rw [befV_eq]; split_ifs <;> omega

lemma befE_eval (hw : 2 ≤ w) {st : State} {d : ℕ → ℝ} {DA i x : ℕ}
    (h92 : st.regs 92 = DA) (h90 : st.regs 90 = i) (h95 : st.regs 95 = x)
    (hi : DA + i < 2 ^ w) (hx : DA + x < 2 ^ w)
    (hdi : st.rmem (DA + i) = d i) (hdx : st.rmem (DA + x) = d x) :
    befE.eval w st = some (befV d i x) := by
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hw0 : 0 < w := by omega
  have hb : ∀ (P : Prop) [Decidable P], (if P then 1 else 0 : ℕ) < 2 ^ w := fun P _ => by
    split_ifs <;> omega
  have hm : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then 1 else 0 : ℕ) * (if Q then 1 else 0) < 2 ^ w := fun P Q _ _ => by
    split_ifs <;> omega
  have hm3 : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R],
      (if P then 1 else 0 : ℕ) * (if Q then 1 else 0) * (if R then 1 else 0) < 2 ^ w :=
    fun P Q R _ _ _ => by split_ifs <;> omega
  have hs : ∀ (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S],
      (if P then 1 else 0 : ℕ) + (if Q then 1 else 0) * (if R then 1 else 0) *
        (if S then 1 else 0) < 2 ^ w := fun P Q R S _ _ _ _ => by split_ifs <;> omega
  simp only [befE, dAt, Expr.eval, RExpr.eval, BinOp.eval, h92, h90, h95, hi, hx, hdi, hdx,
    ↓reduceIte, Option.map_some, hw0, hb, hm, hm3, hs, befV]

/-- Counting step for the inner loop. -/
lemma card_filter_Ico_succ (P : ℕ → Prop) [DecidablePred P] {j k : ℕ} (h : j < k) :
    ((Finset.Ico j k).filter P).card =
      (if P j then 1 else 0) + ((Finset.Ico (j + 1) k).filter P).card := by
  rw [← Finset.insert_Ico_add_one_left_eq_Ico h, Finset.filter_insert]
  have hj : j ∉ (Finset.Ico (j + 1) k).filter P := by simp
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem hj]; omega
  · omega

/-- **The inner counting loop.** From `x = j`, `cnt = c ≤ j`, it halts with
`cnt = c + #{x ∈ [j, k) | x before i}`; only registers 95, 96 change. -/
theorem in_run (hw : 2 ≤ w) {ω : ℕ → Bool} {d : ℕ → ℝ} {DA k i : ℕ}
    (hk : k < 2 ^ w) (hD : DA + k < 2 ^ w) (hik : i < k) :
    ∀ (n j c : ℕ) (st : State), j + n = k → c ≤ j → st.regs 95 = j → st.regs 96 = c →
      st.regs 91 = k → st.regs 92 = DA → st.regs 90 = i →
      (∀ x, x < k → st.rmem (DA + x) = d x) →
      ∃ st' cst, Run w p (.loop inGuard inBody) st ω st' cst ∧
        st'.regs 96 = c + ((Finset.Ico j k).filter (fun x => bef d x i)).card ∧
        (∀ r, r ≠ 95 → r ≠ 96 → st'.regs r = st.regs r) ∧ st'.mem = st.mem ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ cst ≤ 45 * n + 4 := by
  have h1 : 1 < 2 ^ w := pow_pos_one (by omega)
  intro n
  induction n with
  | zero =>
    intro j c st hjn _ h95 h96 h91 _ _ _
    have hg : inGuard.eval w st = some 0 := by
      have : ¬ j < k := by omega
      simp [inGuard, Expr.eval, BinOp.eval, h95, h91, this, (show (0:ℕ) < 2 ^ w by omega)]
    refine ⟨st, _, Run.loop_exit hg, ?_, fun _ _ _ => rfl, rfl, rfl, rfl, ?_⟩
    · rw [h96, show j = k by omega]; simp
    · simp [inGuard, Expr.size]
  | succ n ih =>
    intro j c st hjn hcj h95 h96 h91 h92 h90 hrm
    have hjk : j < k := by omega
    have hev := befE_eval hw h92 h90 h95 (by omega) (by omega) (hrm i hik) (hrm j hjk)
    have hbv := befV_le d i j
    set v := befV d i j with hv
    set u1 : State := { st with regs := Function.update st.regs 96 (c + v) } with hu1
    have q1 : Run w p (.assign 96 (.bin .add (.reg 96) befE)) st ω u1 36 := by
      have := Run.assign (w := w) (p := p) (r := 96) (ω := ω) (st := st)
        (e := .bin .add (.reg 96) befE) (v := c + v)
        (by simp [Expr.eval, hev, h96, BinOp.eval, show c + v < 2 ^ w by omega])
      simpa [befE, dAt, Expr.size, RExpr.size] using this
    set u2 : State := { u1 with regs := Function.update u1.regs 95 (j + 1) } with hu2
    have q2 : Run w p (.assign 95 (.bin .add (.reg 95) (.const 1))) u1 ω u2 4 := by
      have := Run.assign (w := w) (p := p) (r := 95) (ω := ω) (st := u1)
        (e := .bin .add (.reg 95) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, u1, h95, h1, show j + 1 < 2 ^ w by omega])
      simpa [Expr.size] using this
    have rb : Run w p inBody st ω u2 (36 + 4 + 1) := q1.seq q2
    have hgo : inGuard.eval w st = some 1 := by
      simp [inGuard, Expr.eval, BinOp.eval, h95, h91, hjk, h1]
    have g : ∀ r, r ≠ 95 → r ≠ 96 → u2.regs r = st.regs r := fun r a b => by
      simp [u2, u1, Function.update_of_ne a, Function.update_of_ne b]
    obtain ⟨st', c', hr', h96', hg', hm', hrm', hp', hc'⟩ :=
      ih (j + 1) (c + v) u2 (by omega) (by omega) (by simp [u2])
        (by simp [u2, u1]) (by rw [g 91 (by norm_num) (by norm_num), h91])
        (by rw [g 92 (by norm_num) (by norm_num), h92])
        (by rw [g 90 (by norm_num) (by norm_num), h90]) (fun x hx => by simp [u2, u1, hrm x hx])
    refine ⟨st', _, Run.loop_iter hgo one_ne_zero rb hr', ?_, fun r a b => by rw [hg' r a b, g r a b],
      by rw [hm'], by rw [hrm'], by rw [hp'], ?_⟩
    · rw [h96', card_filter_Ico_succ _ hjk, hv, befV_eq]; ring
    · simp only [inGuard, Expr.size] at hc' ⊢; omega

/-- **The ranking sort, run.** For `j ≤ i < k` it stores the identifier of `i` at
`OA + rank d k i`; every other word address, real memory and the stream position are unchanged. -/
theorem sortProg_run (hw : 2 ≤ w) {ω : ℕ → Bool} {d : ℕ → ℝ} {idf : ℕ → ℕ} {k DA IA OA : ℕ}
    (hk : k < 2 ^ w) (hD : DA + k < 2 ^ w) (hI : IA + k < 2 ^ w) (hO : OA + k < 2 ^ w)
    (hdisj : ∀ x r, x < k → r < k → IA + x ≠ OA + r) :
    ∀ (n j : ℕ) (st : State), j + n = k → st.regs 90 = j → st.regs 91 = k →
      st.regs 92 = DA → st.regs 93 = IA → st.regs 94 = OA →
      (∀ x, x < k → st.rmem (DA + x) = d x) → (∀ x, x < k → st.mem (IA + x) = idf x) →
      ∃ st' cst, Run w p sortProg st ω st' cst ∧
        (∀ x, j ≤ x → x < k → st'.mem (OA + rank d k x) = idf x) ∧
        (∀ a, (∀ x, j ≤ x → x < k → a ≠ OA + rank d k x) → st'.mem a = st.mem a) ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ cst ≤ (45 * k + 30) * n + 4 := by
  have h1 : 1 < 2 ^ w := pow_pos_one (by omega)
  intro n
  induction n with
  | zero =>
    intro j st hjn h90 h91 _ _ _ _ _
    have hg : outGuard.eval w st = some 0 := by
      have : ¬ j < k := by omega
      simp [outGuard, Expr.eval, BinOp.eval, h90, h91, this, (show (0:ℕ) < 2 ^ w by omega)]
    refine ⟨st, _, Run.loop_exit hg, fun x hx hxk => absurd hxk (by omega), fun _ _ => rfl,
      rfl, rfl, ?_⟩
    simp [outGuard, Expr.size]
  | succ n ih =>
    intro j st hjn h90 h91 h92 h93 h94 hrm hmem
    have hjk : j < k := by omega
    set u1 : State := { st with regs := Function.update st.regs 95 0 } with hu1
    have q1 : Run w p (.assign 95 (.const 0)) st ω u1 2 := by
      have := Run.assign (w := w) (p := p) (r := 95) (ω := ω) (st := st) (e := .const 0) (v := 0)
        (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega])
      simpa [Expr.size] using this
    set u2 : State := { u1 with regs := Function.update u1.regs 96 0 } with hu2
    have q2 : Run w p (.assign 96 (.const 0)) u1 ω u2 2 := by
      have := Run.assign (w := w) (p := p) (r := 96) (ω := ω) (st := u1) (e := .const 0) (v := 0)
        (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega])
      simpa [Expr.size] using this
    have g2 : ∀ r, r ≠ 95 → r ≠ 96 → u2.regs r = st.regs r := fun r a b => by
      simp [u2, u1, Function.update_of_ne a, Function.update_of_ne b]
    obtain ⟨u3, c3, q3, h96', g3, m3, rm3, p3, hc3⟩ :=
      in_run (p := p) (ω := ω) (d := d) (i := j) hw hk hD hjk k 0 0 u2 (by omega) le_rfl
        (by simp [u2, u1]) (by simp [u2])
        (by rw [g2 91 (by norm_num) (by norm_num), h91])
        (by rw [g2 92 (by norm_num) (by norm_num), h92])
        (by rw [g2 90 (by norm_num) (by norm_num), h90]) (fun x hx => by simp [u2, u1, hrm x hx])
    have m2 : u2.mem = st.mem := rfl
    have rm2 : u2.rmem = st.rmem := rfl
    have p2 : u2.pos = st.pos := rfl
    have hrk : u3.regs 96 = rank d k j := by
      rw [h96', zero_add, rank, Finset.range_eq_Ico]
    have hr3 : ∀ r, r ≠ 95 → r ≠ 96 → u3.regs r = st.regs r := fun r a b => by
      rw [g3 r a b, g2 r a b]
    have hrkl : rank d k j < k := rank_lt hjk
    set a0 := OA + rank d k j with ha0
    set u4 : State := { u3 with mem := Function.update u3.mem a0 (idf j), touched := u3.touch a0 }
      with hu4
    have q4 : Run w p (.store (.bin .add (.reg 94) (.reg 96)) (.load (.bin .add (.reg 93) (.reg 90))))
        u3 ω u4 8 := by
      have := Run.store (w := w) (p := p) (ω := ω) (st := u3)
        (a := .bin .add (.reg 94) (.reg 96)) (e := .load (.bin .add (.reg 93) (.reg 90)))
        (x := a0) (v := idf j)
        (by simp [Expr.eval, BinOp.eval, hrk, hr3 94 (by norm_num) (by norm_num), h94, ha0,
              show OA + rank d k j < 2 ^ w by omega])
        (by simp [Expr.eval, BinOp.eval, hr3 93 (by norm_num) (by norm_num),
              hr3 90 (by norm_num) (by norm_num), h93, h90, m3, m2, hmem j hjk,
              show IA + j < 2 ^ w by omega])
      simpa [Expr.size] using this
    set u5 : State := { u4 with regs := Function.update u4.regs 90 (j + 1) } with hu5
    have q5 : Run w p (.assign 90 (.bin .add (.reg 90) (.const 1))) u4 ω u5 4 := by
      have := Run.assign (w := w) (p := p) (r := 90) (ω := ω) (st := u4)
        (e := .bin .add (.reg 90) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, u4, hr3 90 (by norm_num) (by norm_num), h90, h1,
              show j + 1 < 2 ^ w by omega])
      simpa [Expr.size] using this
    have rb : Run w p outBody st ω u5 (2 + (2 + (c3 + (8 + 4 + 1) + 1) + 1) + 1) :=
      q1.seq (q2.seq (q3.seq (q4.seq q5)))
    have hgo : outGuard.eval w st = some 1 := by
      simp [outGuard, Expr.eval, BinOp.eval, h90, h91, hjk, h1]
    have g5 : ∀ r, r ≠ 90 → r ≠ 95 → r ≠ 96 → u5.regs r = st.regs r := fun r a b c => by
      simp only [u5, u4, Function.update_of_ne a]; exact hr3 r b c
    have hm5 : ∀ x, x ≠ a0 → u5.mem x = st.mem x := fun x hx => by
      simp [u5, u4, Function.update_of_ne hx, m3, m2]
    obtain ⟨st', c', hr', hout', hoth', hrm', hp', hc'⟩ :=
      ih (j + 1) u5 (by omega) (by simp [u5])
        (by rw [g5 91 (by norm_num) (by norm_num) (by norm_num), h91])
        (by rw [g5 92 (by norm_num) (by norm_num) (by norm_num), h92])
        (by rw [g5 93 (by norm_num) (by norm_num) (by norm_num), h93])
        (by rw [g5 94 (by norm_num) (by norm_num) (by norm_num), h94])
        (fun x hx => by simp [u5, u4, rm3, rm2, hrm x hx])
        (fun x hx => by rw [hm5 _ (hdisj x _ hx hrkl), hmem x hx])
    refine ⟨st', _, Run.loop_iter hgo one_ne_zero rb hr', fun x hx hxk => ?_, fun a ha => ?_,
      by rw [hrm']; simp [u5, u4, rm3, rm2], by rw [hp']; simp [u5, u4, p3, p2], ?_⟩
    · rcases Nat.eq_or_lt_of_le hx with hjx | hjx
      · subst hjx
        rw [hoth' _ (fun y hy hyk h => by
          have := rank_inj (d := d) hjk hyk (by omega)
          omega)]
        simp [u5, u4, ha0]
      · exact hout' x (by omega) hxk
    · rw [hoth' a (fun y hy hyk => ha y (by omega) hyk), hm5 a (ha j le_rfl hjk)]
    · simp only [outGuard, Expr.size] at hc' hc3 ⊢
      nlinarith [hc', hc3]

/-- **The sorted output.** After `sortProg` from `i = 0`, every position `r < k` of the output
holds the identifier of the unique edge of rank `r`, and positions are in `bef` order. -/
theorem sortProg_sorted (hw : 2 ≤ w) {ω : ℕ → Bool} {d : ℕ → ℝ} {idf : ℕ → ℕ} {k DA IA OA : ℕ}
    (hk : k < 2 ^ w) (hD : DA + k < 2 ^ w) (hI : IA + k < 2 ^ w) (hO : OA + k < 2 ^ w)
    (hdisj : ∀ x r, x < k → r < k → IA + x ≠ OA + r) (st : State) (h90 : st.regs 90 = 0)
    (h91 : st.regs 91 = k) (h92 : st.regs 92 = DA) (h93 : st.regs 93 = IA) (h94 : st.regs 94 = OA)
    (hrm : ∀ x, x < k → st.rmem (DA + x) = d x) (hmem : ∀ x, x < k → st.mem (IA + x) = idf x) :
    ∃ st' cst, Run w p sortProg st ω st' cst ∧
      (∀ r, r < k → ∃ x, x < k ∧ rank d k x = r ∧ st'.mem (OA + r) = idf x) ∧
      (∀ x y, x < k → y < k → (rank d k x < rank d k y ↔ bef d x y)) ∧
      (∀ a, (∀ r, r < k → a ≠ OA + r) → st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ cst ≤ (45 * k + 30) * k + 4 := by
  obtain ⟨st', cst, hr, hout, hoth, hrm', hp, hc⟩ :=
    sortProg_run (p := p) (ω := ω) hw hk hD hI hO hdisj k 0 st (by omega) h90 h91 h92 h93 h94
      hrm hmem
  refine ⟨st', cst, hr, fun r hr' => ?_, fun x y hx hy => rank_lt_rank_iff hx hy,
    fun a ha => hoth a (fun x _ hx => ha _ (rank_lt hx)), hrm', hp, hc⟩
  obtain ⟨x, hx, hxr⟩ := rank_surj (d := d) hr'
  exact ⟨x, hx, hxr, by rw [← hxr]; exact hout x (Nat.zero_le _) hx⟩

end Prog

end

end ExactMinCut.Section10.LevelTables2

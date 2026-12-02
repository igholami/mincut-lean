import Mathlib
import ExactMinCut.Section05.PrepFast

/-!
# A verified stable bucket (counting) sort in linear time

Paper reference: §5.3 ("Stable bucket sorting on their integer edge identifiers removes duplicate
unordered pairs in linear time") and Lemma 5.7 ("Sort the records by increasing left endpoint,
decreasing right endpoint, and decreasing full-shore cardinality, in that order. Three stable
bucket-sort passes suffice because all keys are integer vertex indices or cardinalities").

## Mathematics

Items `0, …, k−1` with natural keys `key i < K`. Item `x` comes before `y` (`befK`) if its key
is smaller, or the keys are equal and `x < y` (stability). `rankK key k y` is the number of items
before `y`. As for `LevelTables2.rank`: `rankK_lt`, `rankK_lt_rankK_iff`, `rankK_inj`,
`rankK_surj`. `rankK_eq`: the rank splits as (items of smaller key) + (earlier items of the same
key), which is what the program computes.

## The program `csort`, verified

1. `zeroL`: `cnt[b] := 0` for `b < K`;
2. `countL`: `cnt[key i] += 1` for `i < k`;
3. `prefL`: exclusive prefix sums, `cnt[b] := #{i | key i < b}`;
4. `placeL`: for `i < k` in order, `out[cnt[key i]] := i; cnt[key i] += 1`.

`csort_run`: it halts for every bit stream with `mem (OB + rankK key k i) = i` for every `i < k`
(so the output array lists the items stably sorted by key, `rankK_surj`); word memory outside the
count array `[CB, CB + K)` and the output array `[OB, OB + k)` is unchanged; real memory and the
stream position are unchanged; cost `≤ 40 K + 61 k + 40` (linear).
-/

namespace ExactMinCut.Section05.BucketSort

open Finset ExactMinCut.Model
open ExactMinCut.Section09.CountSamplerProgram

noncomputable section

/-! ## The stable order by key -/

section Order

variable (key : ℕ → ℕ)

/-- Item `x` comes before item `y`: smaller key, or the same key and smaller index. -/
def befK (x y : ℕ) : Prop := key x < key y ∨ (key x = key y ∧ x < y)

instance (x y : ℕ) : Decidable (befK key x y) := by unfold befK; infer_instance

/-- The number of items (below `k`) before `y`. -/
def rankK (k y : ℕ) : ℕ := ((range k).filter (fun x => befK key x y)).card

variable {key}

lemma befK_irrefl (x : ℕ) : ¬ befK key x x := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma befK_trans {x y z : ℕ} (h1 : befK key x y) (h2 : befK key y z) : befK key x z := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (by rw [← e2]; exact h1)
  · exact Or.inl (by rw [e1]; exact h2)
  · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩

lemma befK_total {x y : ℕ} (h : x ≠ y) : befK key x y ∨ befK key y x := by
  rcases lt_trichotomy (key x) (key y) with hl | he | hg
  · exact Or.inl (Or.inl hl)
  · rcases lt_or_gt_of_ne h with hxy | hyx
    · exact Or.inl (Or.inr ⟨he, hxy⟩)
    · exact Or.inr (Or.inr ⟨he.symm, hyx⟩)
  · exact Or.inr (Or.inl hg)

lemma rankK_lt {k y : ℕ} (hy : y < k) : rankK key k y < k := by
  unfold rankK
  have hsub : (range k).filter (fun x => befK key x y) ⊂ range k := by
    refine ⟨filter_subset _ _, fun h => ?_⟩
    have := h (mem_range.2 hy)
    exact befK_irrefl y (mem_filter.1 this).2
  simpa using card_lt_card hsub

lemma rankK_lt_of_befK {k x y : ℕ} (hx : x < k) (h : befK key x y) :
    rankK key k x < rankK key k y := by
  unfold rankK
  apply card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · obtain ⟨hzk, hzx⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨hzk, befK_trans hzx h⟩
  · have := hsub (mem_filter.2 ⟨mem_range.2 hx, h⟩)
    exact befK_irrefl x (mem_filter.1 this).2

lemma rankK_lt_rankK_iff {k x y : ℕ} (hx : x < k) (hy : y < k) :
    rankK key k x < rankK key k y ↔ befK key x y := by
  refine ⟨fun h => ?_, rankK_lt_of_befK hx⟩
  by_cases hxy : x = y
  · subst hxy; exact absurd h (lt_irrefl _)
  rcases befK_total (key := key) hxy with h' | h'
  · exact h'
  · exact absurd (rankK_lt_of_befK hy h') (not_lt.2 h.le)

lemma rankK_inj {k x y : ℕ} (hx : x < k) (hy : y < k) (h : rankK key k x = rankK key k y) :
    x = y := by
  by_contra hxy
  rcases befK_total (key := key) hxy with h' | h'
  · exact absurd h (rankK_lt_of_befK hx h').ne
  · exact absurd h (rankK_lt_of_befK hy h').ne'

/-- Every position below `k` is the rank of exactly one item. -/
lemma rankK_surj {k r : ℕ} (hr : r < k) : ∃ x, x < k ∧ rankK key k x = r := by
  have himg : (range k).image (rankK key k) = range k := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
      exact mem_range.2 (rankK_lt (mem_range.1 hx))
    · rw [card_image_of_injOn (fun x hx y hy h =>
        rankK_inj (mem_range.1 hx) (mem_range.1 hy) h)]
  have : r ∈ (range k).image (rankK key k) := by rw [himg]; exact mem_range.2 hr
  obtain ⟨x, hx, hxr⟩ := mem_image.1 this
  exact ⟨x, mem_range.1 hx, hxr⟩

variable (key)

/-- Items below `j` with key `b`. -/
def cntK (j b : ℕ) : ℕ := ((range j).filter (fun i => key i = b)).card

/-- Items below `k` with key `< b`. -/
def startK (k b : ℕ) : ℕ := ((range k).filter (fun i => key i < b)).card

variable {key}

lemma cntK_succ (j b : ℕ) :
    cntK key (j + 1) b = cntK key j b + if key j = b then 1 else 0 := by
  unfold cntK
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma cntK_le (j b : ℕ) : cntK key j b ≤ j := by
  unfold cntK; exact (card_filter_le _ _).trans (by simp)

lemma startK_succ (k b : ℕ) :
    startK key k (b + 1) = startK key k b + cntK key k b := by
  unfold startK cntK
  rw [← card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_filter, mem_union, mem_range]; omega
  · rw [disjoint_filter]; intro i _ h1 h2; omega

lemma startK_le (k b : ℕ) : startK key k b ≤ k := by
  unfold startK; exact (card_filter_le _ _).trans (by simp)

/-- **The rank splits**: items of smaller key, then earlier items of the same key. -/
lemma rankK_eq {k y : ℕ} (hy : y < k) :
    rankK key k y = startK key k (key y) + cntK key y (key y) := by
  unfold rankK startK cntK
  have hs : (range k).filter (fun x => befK key x y) =
      (range k).filter (fun i => key i < key y) ∪ (range y).filter (fun i => key i = key y) := by
    ext i
    simp only [mem_filter, mem_union, mem_range]
    unfold befK
    constructor
    · rintro ⟨h1, h2 | ⟨h3, h4⟩⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h4, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨by omega, Or.inr ⟨h2, h1⟩⟩
  rw [hs, card_union_of_disjoint]
  exact disjoint_left.2 (fun i h1 h2 => by simp only [mem_filter] at h1 h2; omega)

lemma startK_add_cntK_le {k b : ℕ} {j : ℕ}
    (hj : j ≤ k) : startK key k b + cntK key j b ≤ k := by
  have h1 : startK key k b + cntK key k b ≤ k := by
    rw [← startK_succ]; exact startK_le k (b + 1)
  have h2 : cntK key j b ≤ cntK key k b := by
    unfold cntK; exact card_le_card (fun i hi => by
      simp only [mem_filter, mem_range] at hi ⊢; exact ⟨by omega, hi.2⟩)
  omega

end Order

/-! ## The program -/

section Prog

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `c + r50`. -/
def a50 (c : ℕ) : Expr := .bin .add (.const c) (.reg 50)

/-- `c + r53`. -/
def a53 (c : ℕ) : Expr := .bin .add (.const c) (.reg 53)

/-- `r50 := r50 + 1`. -/
def inc50 : Stmt := .assign 50 (.bin .add (.reg 50) (.const 1))

/-- Guard `r50 < K`. -/
def g50 (K : ℕ) : Expr := .bin .lt (.reg 50) (.const K)

/-- `cnt[b] := 0` for `b < K`. -/
def zeroL (K CB : ℕ) : Stmt := .loop (g50 K) (.seq (.store (a50 CB) (.const 0)) inc50)

/-- `cnt[key i] += 1` for `i < k`. -/
def countL (k KB CB : ℕ) : Stmt :=
  .loop (g50 k) (.seq (.assign 53 (.load (a50 KB)))
    (.seq (.store (a53 CB) (.bin .add (.load (a53 CB)) (.const 1))) inc50))

/-- Exclusive prefix sums: `t := cnt[b]; cnt[b] := s; s := s + t`. -/
def prefL (K CB : ℕ) : Stmt :=
  .loop (g50 K) (.seq (.assign 52 (.load (a50 CB)))
    (.seq (.store (a50 CB) (.reg 51)) (.seq (.assign 51 (.bin .add (.reg 51) (.reg 52))) inc50)))

/-- `out[cnt[key i]] := i; cnt[key i] += 1` for `i < k`. -/
def placeL (k KB CB OB : ℕ) : Stmt :=
  .loop (g50 k) (.seq (.assign 53 (.load (a50 KB)))
    (.seq (.store (.bin .add (.const OB) (.load (a53 CB))) (.reg 50))
      (.seq (.store (a53 CB) (.bin .add (.load (a53 CB)) (.const 1))) inc50)))

/-- `r50 := 0`. -/
def z50 : Stmt := .assign 50 (.const 0)

/-- **The stable bucket sort.** -/
def csort (k K KB CB OB : ℕ) : Stmt :=
  .seq z50 (.seq (zeroL K CB) (.seq z50 (.seq (countL k KB CB)
    (.seq z50 (.seq (.assign 51 (.const 0)) (.seq (prefL K CB) (.seq z50 (placeL k KB CB OB))))))))

lemma g50_eval {st : State} {K j : ℕ} (hK : K < 2 ^ w) (h1 : 1 < 2 ^ w) (h : st.regs 50 = j) :
    (g50 K).eval w st = some (if j < K then 1 else 0) := by
  by_cases hj : j < K
  · simp [g50, Expr.eval, BinOp.eval, h, hK, hj, h1]
  · simp [g50, Expr.eval, BinOp.eval, h, hK, hj, (show (0:ℕ) < 2 ^ w by omega)]

lemma inc50_run {st : State} {j : ℕ} (h : st.regs 50 = j) (hj : j + 1 < 2 ^ w) (h1 : 1 < 2 ^ w) :
    Run w p inc50 st ω { st with regs := Function.update st.regs 50 (j + 1) } 4 := by
  have := Run.assign (w := w) (p := p) (r := 50) (ω := ω) (st := st)
    (e := .bin .add (.reg 50) (.const 1)) (v := j + 1)
    (by simp [Expr.eval, BinOp.eval, h, h1, hj])
  simpa [Expr.size, inc50] using this

lemma z50_run (st : State) (h1 : 1 < 2 ^ w) :
    Run w p z50 st ω { st with regs := Function.update st.regs 50 0 } 2 := by
  have := Run.assign (w := w) (p := p) (r := 50) (ω := ω) (st := st) (e := .const 0) (v := 0)
    (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega])
  simpa [Expr.size, z50] using this

lemma a_eval {st : State} {r c j : ℕ} (h : st.regs r = j) (hc : c + j < 2 ^ w) :
    (Expr.bin .add (.const c) (.reg r)).eval w st = some (c + j) := by
  simp [Expr.eval, BinOp.eval, h, hc, show c < 2 ^ w by omega]

theorem zeroL_run (h1 : 1 < 2 ^ w) {K CB : ℕ} (hw : CB + K < 2 ^ w) :
    ∀ k j (st : State), j + k = K → st.regs 50 = j →
      ∃ st' c, Run w p (zeroL K CB) st ω st' c ∧
        (∀ b, j ≤ b → b < K → st'.mem (CB + b) = 0) ∧
        (∀ x, (x < CB + j ∨ CB + K ≤ x) → st'.mem x = st.mem x) ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 14 * k + 4 := by
  intro k
  induction k with
  | zero =>
    intro j st hjk h50
    have hg := g50_eval (w := w) (K := K) (by omega) h1 h50
    simp only [show ¬ j < K by omega, ↓reduceIte] at hg
    exact ⟨st, _, Run.loop_exit hg, fun b hb hbK => absurd hbK (by omega), fun _ _ => rfl, rfl,
      rfl, by simp [g50, Expr.size]⟩
  | succ k ih =>
    intro j st hjk h50
    have hjK : j < K := by omega
    have hg := g50_eval (w := w) (K := K) (by omega) h1 h50
    simp only [hjK, ↓reduceIte] at hg
    set u1 : State :=
      { st with mem := Function.update st.mem (CB + j) 0, touched := st.touch (CB + j) }
    have q1 : Run w p (.store (a50 CB) (.const 0)) st ω u1 5 := by
      have := Run.store (w := w) (p := p) (ω := ω) (st := st) (a := a50 CB) (e := .const 0)
        (x := CB + j) (v := 0) (a_eval h50 (by omega)) (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega])
      simpa [a50, Expr.size] using this
    have q2 := inc50_run (p := p) (ω := ω) (st := u1) (j := j) h50 (by omega) h1
    set u2 : State := { u1 with regs := Function.update u1.regs 50 (j + 1) }
    obtain ⟨st', c', hr', hout, hfr, hrm, hps, hc'⟩ := ih (j + 1) u2 (by omega) (by simp [u2])
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', fun b hb hbK => ?_,
      fun x hx => ?_, by rw [hrm], by rw [hps], ?_⟩
    · rcases Nat.eq_or_lt_of_le hb with rfl | hlt
      · rw [hfr _ (Or.inl (by omega))]; simp [u2, u1]
      · exact hout b hlt hbK
    · rw [hfr x (by omega)]
      simp [u2, u1, Function.update_of_ne (show x ≠ CB + j by omega)]
    · simp only [g50, Expr.size] at hc' ⊢; omega

/-- The state after a word store. -/
def wSt (st : State) (x v : ℕ) : State :=
  { st with mem := Function.update st.mem x v, touched := st.touch x }

lemma ld_eval {st : State} {r c j : ℕ} (h : st.regs r = j) (hc : c + j < 2 ^ w) :
    (Expr.load (.bin .add (.const c) (.reg r))).eval w st = some (st.mem (c + j)) := by
  simp [Expr.eval, BinOp.eval, h, hc, show c < 2 ^ w by omega]

theorem countL_run (h1 : 1 < 2 ^ w) {k K KB CB : ℕ} {key : ℕ → ℕ} (hKB : KB + k < 2 ^ w)
    (hCB : CB + K < 2 ^ w) (hkey : ∀ i < k, key i < K) (hd : KB + k ≤ CB ∨ CB + K ≤ KB) :
    ∀ r j (st : State), j + r = k → st.regs 50 = j → (∀ i < k, st.mem (KB + i) = key i) →
      (∀ b < K, st.mem (CB + b) = cntK key j b) →
      ∃ st' c, Run w p (countL k KB CB) st ω st' c ∧ (∀ b < K, st'.mem (CB + b) = cntK key k b) ∧
        (∀ x, (x < CB ∨ CB + K ≤ x) → st'.mem x = st.mem x) ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 26 * r + 4 := by
  intro r
  induction r with
  | zero =>
    intro j st hjk h50 _ hc
    have hg := g50_eval (w := w) (K := k) (by omega) h1 h50
    simp only [show ¬ j < k by omega, ↓reduceIte] at hg
    exact ⟨st, _, Run.loop_exit hg, fun b hb => by rw [hc b hb, show j = k by omega],
      fun _ _ => rfl, rfl, rfl, by simp [g50, Expr.size]⟩
  | succ r ih =>
    intro j st hjk h50 hK hc
    have hjk' : j < k := by omega
    have hg := g50_eval (w := w) (K := k) (by omega) h1 h50
    simp only [hjk', ↓reduceIte] at hg
    have hkj := hkey j hjk'
    set u1 : State := { st with regs := Function.update st.regs 53 (key j) }
    have q1 : Run w p (.assign 53 (.load (a50 KB))) st ω u1 5 := by
      have := Run.assign (w := w) (p := p) (r := 53) (ω := ω) (st := st)
        (e := .load (a50 KB)) (v := key j) (by rw [a50, ld_eval h50 (by omega), hK j hjk'])
      simpa [a50, Expr.size] using this
    have hcnt := cntK_le (key := key) j (key j)
    set u2 : State := wSt u1 (CB + key j) (cntK key j (key j) + 1)
    have q2 : Run w p (.store (a53 CB) (.bin .add (.load (a53 CB)) (.const 1))) u1 ω u2 10 := by
      have := Run.store (w := w) (p := p) (ω := ω) (st := u1) (a := a53 CB)
        (e := .bin .add (.load (a53 CB)) (.const 1)) (x := CB + key j)
        (v := cntK key j (key j) + 1) (a_eval (by simp [u1]) (by omega))
        (by
          have hl := ld_eval (w := w) (st := u1) (r := 53) (c := CB) (j := key j) (by simp [u1])
            (by omega)
          simp only [Expr.eval, a53] at hl ⊢
          rw [hl]
          simp [BinOp.eval, h1, u1, hc _ hkj, show cntK key j (key j) + 1 < 2 ^ w by omega])
      simpa [a53, Expr.size, wSt, u2] using this
    have q3 := inc50_run (p := p) (ω := ω) (st := u2) (j := j) (by simp [u2, u1, wSt, h50]) (by omega) h1
    set u3 : State := { u2 with regs := Function.update u2.regs 50 (j + 1) }
    obtain ⟨st', c', hr', hout, hfr, hrm, hps, hc'⟩ := ih (j + 1) u3 (by omega) (by simp [u3])
      (fun i hi => by
        simp only [u3, u2, u1, wSt, wSt]
        rw [Function.update_of_ne (by omega)]; exact hK i hi)
      (fun b hb => by
        simp only [u3, u2, u1, wSt, cntK_succ]
        by_cases hbj : key j = b
        · subst hbj; simp
        · rw [Function.update_of_ne (by omega), hc b hb]; simp [hbj])
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq (q2.seq q3)) hr', hout,
      fun x hx => ?_, by rw [hrm]; rfl, by rw [hps]; rfl, ?_⟩
    · rw [hfr x hx]
      simp [u3, u2, u1, wSt, Function.update_of_ne (show x ≠ CB + key j by omega)]
    · simp only [g50, Expr.size] at hc' ⊢; omega

theorem prefL_run (h1 : 1 < 2 ^ w) {k K CB : ℕ} {key : ℕ → ℕ} (hk : k < 2 ^ w)
    (hCB : CB + K < 2 ^ w) :
    ∀ r j (st : State), j + r = K → st.regs 50 = j → st.regs 51 = startK key k j →
      (∀ b < j, st.mem (CB + b) = startK key k b) →
      (∀ b, j ≤ b → b < K → st.mem (CB + b) = cntK key k b) →
      ∃ st' c, Run w p (prefL K CB) st ω st' c ∧ (∀ b < K, st'.mem (CB + b) = startK key k b) ∧
        (∀ x, (x < CB ∨ CB + K ≤ x) → st'.mem x = st.mem x) ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 26 * r + 4 := by
  intro r
  induction r with
  | zero =>
    intro j st hjk h50 _ hlo _
    have hg := g50_eval (w := w) (K := K) (by omega) h1 h50
    simp only [show ¬ j < K by omega, ↓reduceIte] at hg
    exact ⟨st, _, Run.loop_exit hg, fun b hb => hlo b (by omega), fun _ _ => rfl, rfl, rfl,
      by simp [g50, Expr.size]⟩
  | succ r ih =>
    intro j st hjk h50 h51 hlo hhi
    have hjK : j < K := by omega
    have hg := g50_eval (w := w) (K := K) (by omega) h1 h50
    simp only [hjK, ↓reduceIte] at hg
    set u1 : State := { st with regs := Function.update st.regs 52 (cntK key k j) }
    have q1 : Run w p (.assign 52 (.load (a50 CB))) st ω u1 5 := by
      have := Run.assign (w := w) (p := p) (r := 52) (ω := ω) (st := st)
        (e := .load (a50 CB)) (v := cntK key k j)
        (by rw [a50, ld_eval h50 (by omega), hhi j le_rfl hjK])
      simpa [a50, Expr.size] using this
    set u2 : State := wSt u1 (CB + j) (startK key k j)
    have q2 : Run w p (.store (a50 CB) (.reg 51)) u1 ω u2 5 := by
      have := Run.store (w := w) (p := p) (ω := ω) (st := u1) (a := a50 CB) (e := .reg 51)
        (x := CB + j) (v := startK key k j) (a_eval (by simp [u1, h50]) (by omega))
        (by simp [Expr.eval, u1, h51])
      simpa [a50, Expr.size, wSt, u2] using this
    have hs1 := startK_succ (key := key) k j
    have hsl := startK_le (key := key) k (j + 1)
    set u3 : State := { u2 with regs := Function.update u2.regs 51 (startK key k (j + 1)) }
    have q3 : Run w p (.assign 51 (.bin .add (.reg 51) (.reg 52))) u2 ω u3 4 := by
      have := Run.assign (w := w) (p := p) (r := 51) (ω := ω) (st := u2)
        (e := .bin .add (.reg 51) (.reg 52)) (v := startK key k (j + 1))
        (by simp [Expr.eval, BinOp.eval, u2, u1, wSt, h51, hs1, show startK key k j + cntK key k j <
          2 ^ w by omega])
      simpa [Expr.size] using this
    have q4 := inc50_run (p := p) (ω := ω) (st := u3) (j := j) (by simp [u3, u2, u1, wSt, h50])
      (by omega) h1
    set u4 : State := { u3 with regs := Function.update u3.regs 50 (j + 1) }
    obtain ⟨st', c', hr', hout, hfr, hrm, hps, hc'⟩ := ih (j + 1) u4 (by omega) (by simp [u4])
      (by simp [u4, u3])
      (fun b hb => by
        simp only [u4, u3, u2, u1, wSt, wSt]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
        · rw [Function.update_of_ne (by omega)]; exact hlo b hb
        · simp)
      (fun b hb hbK => by
        simp only [u4, u3, u2, u1, wSt, wSt]
        rw [Function.update_of_ne (by omega)]; exact hhi b (by omega) hbK)
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq (q2.seq (q3.seq q4))) hr', hout,
      fun x hx => ?_, by rw [hrm]; rfl, by rw [hps]; rfl, ?_⟩
    · rw [hfr x hx]
      simp [u4, u3, u2, u1, wSt, Function.update_of_ne (show x ≠ CB + j by omega)]
    · simp only [g50, Expr.size] at hc' ⊢; omega

theorem placeL_run (h1 : 1 < 2 ^ w) {k K KB CB OB : ℕ} {key : ℕ → ℕ} (hKB : KB + k < 2 ^ w)
    (hCB : CB + K < 2 ^ w) (hOB : OB + k < 2 ^ w) (hkey : ∀ i < k, key i < K)
    (hd1 : KB + k ≤ CB ∨ CB + K ≤ KB) (hd2 : KB + k ≤ OB ∨ OB + k ≤ KB)
    (hd3 : CB + K ≤ OB ∨ OB + k ≤ CB) :
    ∀ r j (st : State), j + r = k → st.regs 50 = j → (∀ i < k, st.mem (KB + i) = key i) →
      (∀ b < K, st.mem (CB + b) = startK key k b + cntK key j b) →
      ∃ st' c, Run w p (placeL k KB CB OB) st ω st' c ∧
        (∀ i, j ≤ i → i < k → st'.mem (OB + rankK key k i) = i) ∧
        (∀ x, (x < CB ∨ CB + K ≤ x) → (x < OB ∨ OB + k ≤ x) → st'.mem x = st.mem x) ∧
        (∀ i, i < j → st'.mem (OB + rankK key k i) = st.mem (OB + rankK key k i)) ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 35 * r + 4 := by
  intro r
  induction r with
  | zero =>
    intro j st hjk h50 _ _
    have hg := g50_eval (w := w) (K := k) (by omega) h1 h50
    simp only [show ¬ j < k by omega, ↓reduceIte] at hg
    exact ⟨st, _, Run.loop_exit hg, fun i hi hik => absurd hik (by omega), fun _ _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, by simp [g50, Expr.size]⟩
  | succ r ih =>
    intro j st hjk h50 hK hc
    have hjk' : j < k := by omega
    have hg := g50_eval (w := w) (K := k) (by omega) h1 h50
    simp only [hjk', ↓reduceIte] at hg
    have hkj := hkey j hjk'
    have hrk := rankK_eq (key := key) hjk'
    have hrl := rankK_lt (key := key) hjk'
    set u1 : State := { st with regs := Function.update st.regs 53 (key j) }
    have q1 : Run w p (.assign 53 (.load (a50 KB))) st ω u1 5 := by
      have := Run.assign (w := w) (p := p) (r := 53) (ω := ω) (st := st)
        (e := .load (a50 KB)) (v := key j) (by rw [a50, ld_eval h50 (by omega), hK j hjk'])
      simpa [a50, Expr.size] using this
    set a0 := OB + rankK key k j
    set u2 : State := wSt u1 a0 j
    have q2 : Run w p (.store (.bin .add (.const OB) (.load (a53 CB))) (.reg 50)) u1 ω u2 8 := by
      have hl := ld_eval (w := w) (st := u1) (r := 53) (c := CB) (j := key j) (by simp [u1])
        (by omega)
      have := Run.store (w := w) (p := p) (ω := ω) (st := u1)
        (a := .bin .add (.const OB) (.load (a53 CB))) (e := .reg 50) (x := a0) (v := j)
        (by
          simp only [Expr.eval, a53] at hl ⊢
          rw [hl]
          simp [BinOp.eval, u1, hc _ hkj, a0, hrk, show OB < 2 ^ w by omega,
            show OB + (startK key k (key j) + cntK key j (key j)) < 2 ^ w by omega])
        (by simp [Expr.eval, u1, h50])
      simpa [a53, Expr.size, wSt, u2] using this
    have hle := startK_add_cntK_le (key := key) (k := k) (b := key j) (j := j + 1) (by omega)
    have hsucc : cntK key (j + 1) (key j) = cntK key j (key j) + 1 := by rw [cntK_succ]; simp
    set u3 : State := wSt u2 (CB + key j) (startK key k (key j) + cntK key (j + 1) (key j))
    have q3 : Run w p (.store (a53 CB) (.bin .add (.load (a53 CB)) (.const 1))) u2 ω u3 10 := by
      have hl := ld_eval (w := w) (st := u2) (r := 53) (c := CB) (j := key j) (by simp [u2, u1, wSt])
        (by omega)
      have hm2 : u2.mem (CB + key j) = startK key k (key j) + cntK key j (key j) := by
        simp only [u2, u1, wSt]; rw [Function.update_of_ne (by omega)]; exact hc _ hkj
      have := Run.store (w := w) (p := p) (ω := ω) (st := u2) (a := a53 CB)
        (e := .bin .add (.load (a53 CB)) (.const 1)) (x := CB + key j)
        (v := startK key k (key j) + cntK key (j + 1) (key j))
        (a_eval (by simp [u2, u1, wSt]) (by omega))
        (by
          rw [hm2] at hl
          have hv : startK key k (key j) + cntK key j (key j) + 1 < 2 ^ w := by omega
          have hl' : (Expr.load (a53 CB)).eval w u2 =
              some (startK key k (key j) + cntK key j (key j)) := hl
          rw [Expr.eval, hl']
          simp [Expr.eval, BinOp.eval, h1, hsucc, hv]; omega)
      simpa [a53, Expr.size, wSt, u3] using this
    have q4 := inc50_run (p := p) (ω := ω) (st := u3) (j := j) (by simp [u3, u2, u1, wSt, h50])
      (by omega) h1
    set u4 : State := { u3 with regs := Function.update u3.regs 50 (j + 1) }
    have hne : ∀ i, i < k → OB + rankK key k i ≠ CB + key j := fun i hi => by
      have := rankK_lt (key := key) hi; omega
    obtain ⟨st', c', hr', hout, hfr, hold, hrm, hps, hc'⟩ := ih (j + 1) u4 (by omega)
      (by simp [u4])
      (fun i hi => by
        simp only [u4, u3, u2, u1, wSt, wSt]
        have := rankK_lt (key := key) hjk'
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hK i hi)
      (fun b hb => by
        simp only [u4, u3, u2, u1, wSt, cntK_succ]
        by_cases hbj : key j = b
        · subst hbj; simp
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hc b hb]
          simp [hbj])
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq (q2.seq (q3.seq q4))) hr',
      fun i hi hik => ?_, fun x hx hx' => ?_, fun i hi => ?_, by rw [hrm]; rfl, by rw [hps]; rfl, ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · rw [hold j (by omega)]
        simp only [u4, u3, u2, wSt]
        rw [Function.update_of_ne (hne j hik)]; simp [a0]
      · exact hout i hlt hik
    · rw [hfr x hx hx']
      simp only [u4, u3, u2, u1, wSt, wSt]
      rw [Function.update_of_ne (show x ≠ CB + key j by omega),
        Function.update_of_ne (show x ≠ a0 by omega)]
    · rw [hold i (by omega)]
      simp only [u4, u3, u2, u1, wSt, wSt]
      have hik : i < k := by omega
      rw [Function.update_of_ne (hne i hik),
        Function.update_of_ne (fun h => absurd (rankK_inj (key := key) hik hjk' (by simp only [a0] at h; omega)) (by omega))]
    · simp only [g50, Expr.size] at hc' ⊢; omega

/-- **The stable bucket sort, run.** Items `i < k` with keys `key i < K` at `KB + i`; count
array `[CB, CB + K)`, output `[OB, OB + k)`, pairwise disjoint. For every bit stream `csort`
halts with item `i` at `OB + rankK key k i`; every other cell outside the count array is
unchanged (in particular the keys); real memory and the stream position are unchanged; cost
`≤ 40 K + 61 k + 40`. -/
theorem csort_run (h1 : 1 < 2 ^ w) {k K KB CB OB : ℕ} {key : ℕ → ℕ} (hKB : KB + k < 2 ^ w)
    (hCB : CB + K < 2 ^ w) (hOB : OB + k < 2 ^ w) (hkey : ∀ i < k, key i < K)
    (hd1 : KB + k ≤ CB ∨ CB + K ≤ KB) (hd2 : KB + k ≤ OB ∨ OB + k ≤ KB)
    (hd3 : CB + K ≤ OB ∨ OB + k ≤ CB) (st : State) (hK : ∀ i < k, st.mem (KB + i) = key i) :
    ∃ st' c, Run w p (csort k K KB CB OB) st ω st' c ∧
      (∀ i < k, st'.mem (OB + rankK key k i) = i) ∧
      (∀ x, (x < CB ∨ CB + K ≤ x) → (x < OB ∨ OB + k ≤ x) → st'.mem x = st.mem x) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 40 * K + 61 * k + 40 := by
  have hk : k < 2 ^ w := by omega
  have q1 := z50_run (p := p) (ω := ω) st h1
  obtain ⟨s2, c2, q2, o2, f2, rm2, p2, cc2⟩ := zeroL_run (p := p) (ω := ω) h1 hCB K 0
    { st with regs := Function.update st.regs 50 0 } (by omega) (by simp)
  have q3 := z50_run (p := p) (ω := ω) s2 h1
  obtain ⟨s4, c4, q4, o4, f4, rm4, p4, cc4⟩ := countL_run (p := p) (ω := ω) (key := key) h1 hKB
    hCB hkey hd1 k 0 { s2 with regs := Function.update s2.regs 50 0 } (by omega) (by simp)
    (fun i hi => by show s2.mem _ = _; rw [f2 _ (by omega)]; exact hK i hi)
    (fun b hb => by show s2.mem _ = _; rw [o2 b (Nat.zero_le _) hb]; simp [cntK])
  have q5 := z50_run (p := p) (ω := ω) s4 h1
  set s5 : State := { s4 with regs := Function.update s4.regs 50 0 }
  have q6 := Run.assign (w := w) (p := p) (r := 51) (ω := ω) (st := s5) (e := .const 0) (v := 0)
    (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega])
  obtain ⟨s7, c7, q7, o7, f7, rm7, p7, cc7⟩ := prefL_run (p := p) (ω := ω) (key := key) (k := k)
    h1 hk hCB K 0 { s5 with regs := Function.update s5.regs 51 0 } (by omega) (by simp [s5])
    (by simp [startK]) (fun b hb => absurd hb (by omega))
    (fun b _ hb => by show s4.mem _ = _; exact o4 b hb)
  have q8 := z50_run (p := p) (ω := ω) s7 h1
  obtain ⟨s9, c9, q9, o9, f9, -, rm9, p9, cc9⟩ := placeL_run (p := p) (ω := ω) (key := key) h1
    hKB hCB hOB hkey hd1 hd2 hd3 k 0 { s7 with regs := Function.update s7.regs 50 0 } (by omega)
    (by simp)
    (fun i hi => by
      show s7.mem _ = _
      rw [f7 _ (by omega)]; show s4.mem _ = _
      rw [f4 _ (by omega)]; show s2.mem _ = _
      rw [f2 _ (by omega)]; exact hK i hi)
    (fun b hb => by show s7.mem _ = _; rw [o7 b hb]; simp [cntK])
  refine ⟨s9, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq q9))))))),
    fun i hi => o9 i (Nat.zero_le _) hi, fun x hx hx' => ?_, ?_, ?_, ?_⟩
  · rw [f9 x hx hx']; show s7.mem x = _
    rw [f7 x hx]; show s4.mem x = _
    rw [f4 x hx]; show s2.mem x = _
    rw [f2 x (by omega)]
  · rw [rm9]; show s7.rmem = _; rw [rm7]; show s4.rmem = _; rw [rm4]; show s2.rmem = _; rw [rm2]
  · rw [p9]; show s7.pos = _; rw [p7]; show s4.pos = _; rw [p4]; show s2.pos = _; rw [p2]
  · simp only [Expr.size] at *; omega

end Prog

end

end ExactMinCut.Section05.BucketSort

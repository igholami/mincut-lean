import Mathlib
import ExactMinCut.Model.Logic
import ExactMinCut.Model.Programs.UFPathCompress

/-!
# Union–find with union by rank and path compression on the machine

Machine programs (`Model/Machine.lean`) for the forest of `Model/Programs/UFPathCompress.lean`,
verified with the cost-annotated program logic (`Model/Logic.lean`).

**Memory layout.** Register `2 = B`. The parent of element `z` is at word address `B + 2z`, its
rank at `B + 2z + 1` (interleaved, so that writing one array never changes the other as a
function). The pure state read from memory is `(PF M B, RF M B)`.

**Programs.**
* `findProg` (argument in register `4`, root returned in register `5`): first pass climbs to the
  root, second pass rewrites every parent on the path to the root (two-pass path compression).
* `linkProg` (roots in registers `9` and `5`): union by rank.
* `unionProg` (arguments in registers `4`, `8`): find, find, link if the roots differ.
* `ufProg`: initialise the singleton forest on `[0, n)` (`initLoop`), then run a list of operations
  stored as words `(tag, x, y)` at `Bo + 3i` (`opsLoop`).

## Main results

* `findProg_triple`: afterwards the memory holds exactly `comp n P x` (path compression) and the
  register holds `rt n P x`, ranks unchanged; cost `≤ 42·|path x| + 24`.
* `linkProg_triple`: afterwards the memory holds `link P R a b`; cost `≤ 62`.
* `findOp_triple`, `unionProg_triple`: one operation turns the forest in memory into
  `step n (P, R) op`, at cost `≤ 42·opCost + 130`.
* `initLoop_triple`: the singleton forest on `[0, n)` in `26n + 4` steps.
* `opsLoop_triple`: `q` operations in `42·totalCost + 164q + 4` steps.
* **`ufProg_triple`**: the whole program halts with a forest satisfying the union-by-rank
  invariant whose roots represent the equivalence closure of the united pairs, at cost
  `≤ 42 (#finds + 2n)(G n + 1) + 164 q + 26 n + 15`, i.e. `O((q + n) log* n)` since
  `#finds ≤ 2q` and `G n ≤ s(n) ≤ log* n + 1` (`G_le_depth`, `depth_le_logStar_add_one`).
-/

namespace ExactMinCut.Model.Programs.UFPC

open Finset ExactMinCut.Model

/-! ### Memory representation -/

/-- Parents read from memory. -/
def PF (M : ℕ → ℕ) (B : ℕ) (z : ℕ) : ℕ := M (B + (z + z))

/-- Ranks read from memory. -/
def RF (M : ℕ → ℕ) (B : ℕ) (z : ℕ) : ℕ := M (B + (z + z) + 1)

/-- Address of the parent of the element in register `r`. -/
def pAddr (r : ℕ) : Expr := .bin .add (.reg 2) (.bin .add (.reg r) (.reg r))

/-- Address of the rank of the element in register `r`. -/
def rAddr (r : ℕ) : Expr := .bin .add (pAddr r) (.const 1)

section Helpers

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma pAddr_eval {st : State} {r B c : ℕ} (h2 : st.regs 2 = B) (hr : st.regs r = c)
    (hW : B + (c + c) < 2 ^ w) : (pAddr r).eval w st = some (B + (c + c)) := by
  have h1 : c + c < 2 ^ w := by omega
  simp [pAddr, Expr.eval, BinOp.eval, h2, hr, h1, hW]

lemma rAddr_eval {st : State} {r B c : ℕ} (h2 : st.regs 2 = B) (hr : st.regs r = c)
    (hW : B + (c + c) + 1 < 2 ^ w) : (rAddr r).eval w st = some (B + (c + c) + 1) := by
  have h1 : c + c < 2 ^ w := by omega
  have h3 : (1 : ℕ) < 2 ^ w := by omega
  have h4 : B + (c + c) < 2 ^ w := by omega
  simp [rAddr, pAddr, Expr.eval, BinOp.eval, h2, hr, h1, hW, h3, h4]

lemma PF_store_even {M : ℕ → ℕ} {B a v : ℕ} :
    PF (Function.update M (B + (a + a)) v) B = Function.update (PF M B) a v := by
  funext z
  simp only [PF]
  by_cases h : z = a
  · subst h; simp
  · rw [Function.update_of_ne (by omega), Function.update_of_ne h]; rfl

lemma RF_store_even {M : ℕ → ℕ} {B a v : ℕ} :
    RF (Function.update M (B + (a + a)) v) B = RF M B := by
  funext z
  simp only [RF]
  rw [Function.update_of_ne (by omega)]

lemma PF_store_odd {M : ℕ → ℕ} {B a v : ℕ} :
    PF (Function.update M (B + (a + a) + 1) v) B = PF M B := by
  funext z
  simp only [PF]
  rw [Function.update_of_ne (by omega)]

lemma RF_store_odd {M : ℕ → ℕ} {B a v : ℕ} :
    RF (Function.update M (B + (a + a) + 1) v) B = Function.update (RF M B) a v := by
  funext z
  simp only [RF]
  by_cases h : z = a
  · subst h; simp
  · rw [Function.update_of_ne (by omega), Function.update_of_ne h]; rfl

theorem X_of' {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : ∀ st, P st → Triple w p ω (· = st) s Q B) : Triple w p ω P s Q B :=
  fun st hP => h st hP st rfl

theorem X_assign' {st : State} {r : ℕ} {e : Expr} {v : ℕ} (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.assign r e)
      (fun o st' => o = .normal ∧ st' = { st with regs := Function.update st.regs r v })
      (e.size + 1) :=
  triple_conseq (triple_assign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_store' {st : State} {a e : Expr} {x v : ℕ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.store a e)
      (fun o st' => o = .normal ∧
        st' = { st with mem := Function.update st.mem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_store a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_condT' {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B v : ℕ}
    (he : e.eval w st = some v) (hv : v ≠ 0) (hs : Triple w p ω (· = st) s Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have ht : Triple w p ω (fun x => x = st ∧ e.eval w x = some 0) t Q 0 := by
    rintro x ⟨rfl, h0⟩; rw [he] at h0; exact absurd (Option.some_injective _ h0) hv
  have := triple_cond (Q := Q) (triple_conseq hs (fun x hx => hx.1) (fun _ _ h => h) le_rfl) ht
    (fun x hx => ⟨v, hx ▸ he⟩)
  simpa using this

theorem X_condF' {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (he : e.eval w st = some 0) (ht : Triple w p ω (· = st) t Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have hs : Triple w p ω (fun x => x = st ∧ ∃ v, e.eval w x = some v ∧ v ≠ 0) s Q 0 := by
    rintro x ⟨rfl, v, hv, hv0⟩; rw [he] at hv; exact absurd (Option.some_injective _ hv).symm hv0
  have := triple_cond (Q := Q) hs (triple_conseq ht (fun x hx => hx.1) (fun _ _ h => h) le_rfl)
    (fun x hx => ⟨0, hx ▸ he⟩)
  simpa using this

theorem X_nop' {st : State} :
    Triple w p ω (· = st) .nop (fun o x => o = .normal ∧ x = st) 1 :=
  triple_conseq (triple_nop _) (fun _ hx => ⟨rfl, hx⟩) (fun _ _ h => h) le_rfl

lemma eval_bin_some {st : State} {op : BinOp} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : op.eval x y < 2 ^ w) :
    (Expr.bin op a b).eval w st = some (op.eval x y) := by
  simp [Expr.eval, ha, hb, h]

end Helpers

/-! ### Find with two-pass path compression -/

/-- Climb: `r5 := x; while P[r5] ≠ r5 do r5 := P[r5]`. -/
def findA : Stmt :=
  .seq (.assign 5 (.reg 4))
    (.loop (.bin .eq (.bin .eq (.load (pAddr 5)) (.reg 5)) (.const 0))
      (.assign 5 (.load (pAddr 5))))

/-- Compress: `r6 := x; while r6 ≠ r5 do (r7 := P[r6]; P[r6] := r5; r6 := r7)`. -/
def findB : Stmt :=
  .seq (.assign 6 (.reg 4))
    (.loop (.bin .eq (.bin .eq (.reg 6) (.reg 5)) (.const 0))
      (.seq (.assign 7 (.load (pAddr 6))) (.seq (.store (pAddr 6) (.reg 5)) (.assign 6 (.reg 7)))))

/-- Find with path compression. -/
def findProg : Stmt := .seq findA findB

section Find

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n B : ℕ} {D : ℕ → Finset ℕ}

/-- Registers other than `5, 6, 7` are kept. -/
def KeepF (st st' : State) : Prop := ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → st'.regs r = st.regs r

/-- Invariant of the climb with `k` steps left. -/
def IA (n B x : ℕ) (st0 : State) (k : ℕ) (st : State) : Prop :=
  st.mem = st0.mem ∧ KeepF st0 st ∧ ∃ c < n, st.regs 5 = c ∧
    rt n (PF st0.mem B) c = rt n (PF st0.mem B) x ∧ (path n (PF st0.mem B) c).length = k

theorem findA_triple {st0 : State} {x : ℕ} (I : Inv n (PF st0.mem B) (RF st0.mem B) D)
    (hx : x < n) (h2 : st0.regs 2 = B) (h4 : st0.regs 4 = x) (hW : B + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = st0) findA
      (fun o st => o = .normal ∧ st.mem = st0.mem ∧ KeepF st0 st ∧
        st.regs 5 = rt n (PF st0.mem B) x)
      (18 * (path n (PF st0.mem B) x).length + 14) := by
  set P := PF st0.mem B
  have V := I.toValid
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have b0 : (0 : ℕ) < 2 ^ w := by omega
  have hinit : Triple w p ω (· = st0) (.assign 5 (.reg 4))
      (fun o st => o = .normal ∧ IA n B x st0 (path n P x).length st) 2 := by
    refine triple_conseq (triple_assign 5 (.reg 4) _) (fun st h => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst h
    refine ⟨x, by simp [Expr.eval, h4], rfl, rfl, fun r h5 _ _ => ?_, x, hx, ?_, rfl, rfl⟩
    · simp [Function.update_of_ne h5]
    · simp
  have hgv : ∀ k (st : State), IA n B x st0 k st → ∃ c < n, st.regs 5 = c ∧
      rt n P c = rt n P x ∧ (path n P c).length = k ∧
      (Expr.bin .eq (.bin .eq (.load (pAddr 5)) (.reg 5)) (.const 0)).eval w st =
        some (if P c = c then 0 else 1) := by
    intro k st ⟨hm, hk, c, hc, h5, hrt, hl⟩
    refine ⟨c, hc, h5, hrt, hl, ?_⟩
    have hk2 : st.regs 2 = B := by rw [hk 2 (by decide) (by decide) (by decide), h2]
    have ha := pAddr_eval (w := w) hk2 h5 (by omega)
    have hPc : st.mem (B + (c + c)) = P c := by rw [hm]; rfl
    have hPn := V.lt c hc
    simp only [Expr.eval, ha, Option.map_some, hPc, h5]
    by_cases hp : P c = c <;> simp [BinOp.eval, hp, b1, b0]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := IA n B x st0)
    (e := .bin .eq (.bin .eq (.load (pAddr 5)) (.reg 5)) (.const 0))
    (body := .assign 5 (.load (pAddr 5))) (b := 7)
    (fun k st hI => by
      obtain ⟨c, hc, -, -, hl, hev⟩ := hgv (k + 1) st hI
      have hne : P c ≠ c := fun h => by rw [path_of_root hc h] at hl; simp at hl
      exact ⟨1, by rw [hev]; simp [hne], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨c, hc, -, -, hl, hev⟩ := hgv 0 st hI
      have hr : P c = c := by
        by_contra hne; rw [path_par V hc hne] at hl; simp at hl
      rw [hev]; simp [hr])
    (fun k => by
      refine triple_conseq (triple_assign 5 _ _) (fun st hI => ?_) (fun _ _ h => h)
        (by simp [Expr.size, pAddr])
      obtain ⟨hm, hk, c, hc, h5, hrt, hl⟩ := hI
      have hk2 : st.regs 2 = B := by rw [hk 2 (by decide) (by decide) (by decide), h2]
      have ha := pAddr_eval (w := w) hk2 h5 (by omega)
      have hne : P c ≠ c := fun h => by rw [path_of_root hc h] at hl; simp at hl
      refine ⟨P c, by simp only [Expr.eval, ha, Option.map_some, hm]; rfl, rfl, hm,
        fun r h5' h6 h7 => ?_, P c, V.lt c hc, by simp, ?_, ?_⟩
      · simp only [Function.update_of_ne h5']; exact hk r h5' h6 h7
      · rw [← rt_par V hc hne, hrt]
      · rw [path_par V hc hne] at hl; simpa using hl)
    (path n P x).length
  refine triple_cost_mono (triple_seq hinit (triple_conseq hloop (fun _ h => h)
    (fun o st ⟨ho, hI⟩ => ?_) le_rfl)) (by simp [Expr.size, pAddr]; omega)
  obtain ⟨c, hc, h5, hrt, hl, -⟩ := hgv 0 st hI
  obtain ⟨hm, hk, -⟩ := hI
  have hr : P c = c := by
    by_contra hne; rw [path_par V hc hne] at hl; simp at hl
  refine ⟨ho, hm, hk, ?_⟩
  rw [h5, ← hrt, rt_of_root hc hr]

/-- Invariant of the compression pass with `k` steps left (`P` the parents before the pass, `r`
the root). -/
def IB (n B x : ℕ) (P : ℕ → ℕ) (r : ℕ) (st1 : State) (k : ℕ) (st : State) : Prop :=
  (∀ q, q ≠ 6 → q ≠ 7 → st.regs q = st1.regs q) ∧ (∀ a < B, st.mem a = st1.mem a) ∧
    RF st.mem B = RF st1.mem B ∧ ∃ c < n, st.regs 6 = c ∧ rt n P c = r ∧
    (path n P c).length = k ∧ (∃ l, path n P x = l ++ path n P c) ∧
    ∀ z, PF st.mem B z = if z ∈ path n P x ∧ z ∉ path n P c then r else P z

theorem findB_triple {st1 : State} {x : ℕ} (I : Inv n (PF st1.mem B) (RF st1.mem B) D)
    (hx : x < n) (h2 : st1.regs 2 = B) (h4 : st1.regs 4 = x)
    (h5 : st1.regs 5 = rt n (PF st1.mem B) x) (hW : B + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = st1) findB
      (fun o st => o = .normal ∧ (∀ q, q ≠ 6 → q ≠ 7 → st.regs q = st1.regs q) ∧
        (∀ a < B, st.mem a = st1.mem a) ∧ RF st.mem B = RF st1.mem B ∧
        PF st.mem B = comp n (PF st1.mem B) x)
      (24 * (path n (PF st1.mem B) x).length + 9) := by
  obtain ⟨P, hP⟩ : ∃ P, PF st1.mem B = P := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, rt n P x = r := ⟨_, rfl⟩
  rw [hP] at I h5 ⊢
  rw [hr] at h5
  have V := I.toValid
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have b0 : (0 : ℕ) < 2 ^ w := by omega
  have hrn : r < n := hr ▸ rt_lt V hx
  have hinit : Triple w p ω (· = st1) (.assign 6 (.reg 4))
      (fun o st => o = .normal ∧ IB n B x P r st1 (path n P x).length st) 2 := by
    refine triple_conseq (triple_assign 6 (.reg 4) _) (fun st h => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst h
    refine ⟨x, by simp [Expr.eval, h4], rfl, fun q h6 _ => ?_, fun a _ => rfl, rfl, x, hx,
      by simp, hr, rfl, ⟨[], rfl⟩, fun z => ?_⟩
    · simp [Function.update_of_ne h6]
    · simp only [↓reduceIte, and_not_self]
      rw [← hP]
  have hgv : ∀ k (st : State), IB n B x P r st1 k st → ∃ c < n, st.regs 6 = c ∧
      (path n P c).length = k ∧
      (Expr.bin .eq (.bin .eq (.reg 6) (.reg 5)) (.const 0)).eval w st =
        some (if P c = c then 0 else 1) := by
    rintro k st ⟨hk, -, -, c, hc, h6, hrt, hl, -, -⟩
    refine ⟨c, hc, h6, hl, ?_⟩
    have h5' : st.regs 5 = r := by rw [hk 5 (by decide) (by decide), h5]
    have hiff : c = r ↔ P c = c := by
      constructor
      · intro h; rw [h, ← hr]; exact rt_isroot V hx
      · intro h; rw [← hrt, rt_of_root hc h]
    have hPr : P r = r := by rw [← hr]; exact rt_isroot V hx
    by_cases hp : P c = c
    · have := hiff.2 hp
      simp [Expr.eval, BinOp.eval, h6, h5', this, b1, b0, hPr]
    · have : c ≠ r := fun h => hp (hiff.1 h)
      simp [Expr.eval, BinOp.eval, h6, h5', this, hp, b1, b0]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := IB n B x P r st1)
    (e := .bin .eq (.bin .eq (.reg 6) (.reg 5)) (.const 0))
    (body := .seq (.assign 7 (.load (pAddr 6))) (.seq (.store (pAddr 6) (.reg 5))
      (.assign 6 (.reg 7)))) (b := 18)
    (fun k st hI => by
      obtain ⟨c, hc, -, hl, hev⟩ := hgv (k + 1) st hI
      have hne : P c ≠ c := fun h => by rw [path_of_root hc h] at hl; simp at hl
      exact ⟨1, by rw [hev]; simp [hne], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨c, hc, -, hl, hev⟩ := hgv 0 st hI
      have hr' : P c = c := by
        by_contra hne; rw [path_par V hc hne] at hl; simp at hl
      rw [hev]; simp [hr'])
    (fun k => by
      refine X_of' fun st hI => ?_
      obtain ⟨hk, hlo, hR, c, hc, h6, hrt, hl, ⟨l, hlx⟩, hPF⟩ := hI
      have hne : P c ≠ c := fun h => by rw [path_of_root hc h] at hl; simp at hl
      have hpc := path_par V hc hne
      have hnd := path_nodup V c hc
      rw [hpc] at hnd
      have hcin : c ∉ path n P (P c) := (List.nodup_cons.1 hnd).1
      have hk2 : st.regs 2 = B := by rw [hk 2 (by decide) (by decide), h2]
      have h5' : st.regs 5 = r := by rw [hk 5 (by decide) (by decide), h5]
      have ha := pAddr_eval (w := w) hk2 h6 (by omega)
      have hcx : c ∈ path n P x := by rw [hlx, hpc]; simp
      have hval : st.mem (B + (c + c)) = P c := by
        have := hPF c
        simp only [PF] at this
        rw [this]
        simp [hpc]
      have e1 : (Expr.load (pAddr 6)).eval w st = some (P c) := by
        simp only [Expr.eval, ha, Option.map_some, hval]
      obtain ⟨s1, hs1⟩ : ∃ s : State, s = { st with regs := Function.update st.regs 7 (P c) } :=
        ⟨_, rfl⟩
      obtain ⟨s2, hs2⟩ : ∃ s : State,
          s = { s1 with mem := Function.update s1.mem (B + (c + c)) r, touched := s1.touch (B + (c + c)) } :=
        ⟨_, rfl⟩
      have e2 : (pAddr 6).eval w s1 = some (B + (c + c)) :=
        pAddr_eval (w := w) (by simp [hs1, hk2]) (by simp [hs1, h6]) (by omega)
      have e3 : (Expr.reg 5).eval w s1 = some r := by simp [hs1, Expr.eval, h5']
      have e4 : (Expr.reg 7).eval w s2 = some (P c) := by simp [hs2, hs1, Expr.eval]
      have t1 := X_assign' (p := p) (ω := ω) (r := 7) e1
      rw [← hs1] at t1
      have t2 := X_store' (p := p) (ω := ω) e2 e3
      rw [← hs2] at t2
      refine triple_conseq (triple_seq t1 (triple_seq t2 (X_assign' (r := 6) e4)))
        (fun _ h => h) ?_ (by simp [Expr.size, pAddr])
      rintro o st' ⟨ho, rfl⟩
      subst hs2 hs1
      refine ⟨ho, fun q h6' h7' => ?_, fun a ha' => ?_, ?_, P c, V.lt c hc, by simp, ?_, ?_,
        ⟨l ++ [c], by rw [hlx, hpc]; simp⟩, fun z => ?_⟩
      · simp only [Function.update_of_ne h6', Function.update_of_ne h7']
        exact hk q h6' h7'
      · simp only
        rw [Function.update_of_ne (by omega)]; exact hlo a ha'
      · simp only; rw [RF_store_even]; exact hR
      · rw [← rt_par V hc hne, hrt]
      · rw [hpc] at hl; simpa using hl
      · simp only
        rw [PF_store_even]
        by_cases hzc : z = c
        · subst hzc; simp [hcx, hcin]
        · rw [Function.update_of_ne hzc, hPF z, hpc]
          simp [hzc])
    (path n P x).length
  refine triple_cost_mono (triple_seq hinit (triple_conseq hloop (fun _ h => h)
    (fun o st ⟨ho, hI⟩ => ?_) le_rfl)) (by simp [Expr.size]; omega)
  obtain ⟨hk, hlo, hR, c, hc, h6, hrt, hl, -, hPF⟩ := hI
  have hr' : P c = c := by
    by_contra hne; rw [path_par V hc hne] at hl; simp at hl
  have hpc : path n P c = [] := path_of_root hc hr'
  have hcr : c = r := by rw [← hrt, rt_of_root hc hr']
  refine ⟨ho, hk, hlo, hR, funext fun z => ?_⟩
  rw [hPF z, hpc]
  simp [comp, hr]

/-- **Find with path compression on the machine.** -/
theorem findProg_triple {st0 : State} {x : ℕ} (I : Inv n (PF st0.mem B) (RF st0.mem B) D)
    (hx : x < n) (h2 : st0.regs 2 = B) (h4 : st0.regs 4 = x) (hW : B + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = st0) findProg
      (fun o st => o = .normal ∧ KeepF st0 st ∧ st.regs 5 = rt n (PF st0.mem B) x ∧
        (∀ a < B, st.mem a = st0.mem a) ∧ RF st.mem B = RF st0.mem B ∧
        PF st.mem B = comp n (PF st0.mem B) x)
      (42 * (path n (PF st0.mem B) x).length + 24) := by
  have hA := findA_triple (p := p) (ω := ω) I hx h2 h4 hW
  refine triple_cost_mono (triple_seq (B₂ := 24 * (path n (PF st0.mem B) x).length + 9) hA
    (X_of' fun st1 ⟨hm, hk, h5⟩ => ?_)) (by omega)
  have h2' : st1.regs 2 = B := by rw [hk 2 (by decide) (by decide) (by decide), h2]
  have h4' : st1.regs 4 = x := by rw [hk 4 (by decide) (by decide) (by decide), h4]
  rw [← hm] at I h5 ⊢
  refine triple_conseq (findB_triple I hx h2' h4' h5 hW) (fun _ h => h) ?_ le_rfl
  rintro o st ⟨ho, hk', hlo, hR, hP⟩
  refine ⟨ho, fun r a b c => ?_, ?_, fun a ha => ?_, hR, hP⟩
  · rw [hk' r b c]; exact hk r a b c
  · rw [hk' 5 (by decide) (by decide)]; exact h5
  · rw [hlo a ha, hm]

end Find

/-! ### Link by rank -/

/-- Link the roots in registers `9` (`a`) and `5` (`b`): if `R b < R a` then `P[b] := a`, else
`P[a] := b` and, on equal ranks, `R[b] := R[b] + 1`. -/
def linkProg : Stmt :=
  .cond (.bin .lt (.load (rAddr 5)) (.load (rAddr 9)))
    (.store (pAddr 5) (.reg 9))
    (.seq (.store (pAddr 9) (.reg 5))
      (.cond (.bin .eq (.load (rAddr 9)) (.load (rAddr 5)))
        (.store (rAddr 5) (.bin .add (.load (rAddr 5)) (.const 1))) .nop))

section LinkM

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n B : ℕ}

theorem linkProg_triple {st0 : State} {a b : ℕ} (V : Valid n (PF st0.mem B) (RF st0.mem B))
    (ha : a < n) (hb : b < n) (h2 : st0.regs 2 = B) (h9 : st0.regs 9 = a) (h5 : st0.regs 5 = b)
    (hW : B + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = st0) linkProg
      (fun o st => o = .normal ∧ st.regs = st0.regs ∧ (∀ c < B, st.mem c = st0.mem c) ∧
        PF st.mem B = (link (PF st0.mem B) (RF st0.mem B) a b).1 ∧
        RF st.mem B = (link (PF st0.mem B) (RF st0.mem B) a b).2) 62 := by
  set P := PF st0.mem B
  set R := RF st0.mem B
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have b0 : (0 : ℕ) < 2 ^ w := by omega
  have hRa := V.rbound a ha
  have hRb := V.rbound b hb
  have ra5 := rAddr_eval (w := w) h2 h5 (by omega)
  have ra9 := rAddr_eval (w := w) h2 h9 (by omega)
  have pa5 := pAddr_eval (w := w) h2 h5 (by omega)
  have pa9 := pAddr_eval (w := w) h2 h9 (by omega)
  have lRa : (Expr.load (rAddr 9)).eval w st0 = some (R a) := by
    simp only [Expr.eval, ra9, Option.map_some]; rfl
  have lRb : (Expr.load (rAddr 5)).eval w st0 = some (R b) := by
    simp only [Expr.eval, ra5, Option.map_some]; rfl
  by_cases hlt : R b < R a
  · have hg : (Expr.bin .lt (.load (rAddr 5)) (.load (rAddr 9))).eval w st0 = some 1 := by
      rw [eval_bin_some lRb lRa (by simp [BinOp.eval, hlt, b1])]; simp [BinOp.eval, hlt]
    refine triple_conseq (X_condT' hg one_ne_zero (X_store' pa5 (v := a) (by simp [Expr.eval, h9])))
      (fun _ h => h) ?_ (by simp [Expr.size, rAddr, pAddr])
    rintro o st ⟨ho, rfl⟩
    have hl : link P R a b = link1 P R b a := by simp only [link, show ¬ R a ≤ R b by omega, ↓reduceIte]
    refine ⟨ho, rfl, fun c hc => Function.update_of_ne (by omega) _ _, ?_, ?_⟩
    · rw [PF_store_even, hl]; rfl
    · rw [RF_store_even, hl]; simp only [link1, show R b ≠ R a by omega, ↓reduceIte]; rfl
  · have hg : (Expr.bin .lt (.load (rAddr 5)) (.load (rAddr 9))).eval w st0 = some 0 := by
      rw [eval_bin_some lRb lRa (by simp [BinOp.eval, hlt, b0])]; simp [BinOp.eval, hlt]
    have hl : link P R a b = link1 P R a b := by simp only [link, show R a ≤ R b by omega, ↓reduceIte]
    obtain ⟨s1, hs1⟩ : ∃ s : State,
        s = { st0 with mem := Function.update st0.mem (B + (a + a)) b, touched := st0.touch (B + (a + a)) } :=
      ⟨_, rfl⟩
    have t1 := X_store' (p := p) (ω := ω) (e := .reg 5) pa9 (v := b) (by simp [Expr.eval, h5])
    rw [← hs1] at t1
    have hR1 : RF s1.mem B = R := by rw [hs1]; exact RF_store_even
    have hP1 : PF s1.mem B = Function.update P a b := by rw [hs1]; exact PF_store_even
    have hr1 : s1.regs = st0.regs := by rw [hs1]
    have lRa1 : (Expr.load (rAddr 9)).eval w s1 = some (R a) := by
      have := rAddr_eval (w := w) (st := s1) (by rw [hr1, h2]) (by rw [hr1, h9]) (by omega)
      simp only [Expr.eval, this, Option.map_some]; rw [← hR1]; rfl
    have lRb1 : (Expr.load (rAddr 5)).eval w s1 = some (R b) := by
      have := rAddr_eval (w := w) (st := s1) (by rw [hr1, h2]) (by rw [hr1, h5]) (by omega)
      simp only [Expr.eval, this, Option.map_some]; rw [← hR1]; rfl
    have hlo1 : ∀ c < B, s1.mem c = st0.mem c := fun c hc => by
      rw [hs1]; exact Function.update_of_ne (by omega) _ _
    refine triple_cost_mono (X_condF' (B := 44) hg ?_) (by simp [Expr.size, rAddr, pAddr])
    by_cases heq : R a = R b
    · have hg2 : (Expr.bin .eq (.load (rAddr 9)) (.load (rAddr 5))).eval w s1 = some 1 := by
        rw [eval_bin_some lRa1 lRb1 (by simp [BinOp.eval, heq, b1])]; simp [BinOp.eval, heq]
      have ra5' := rAddr_eval (w := w) (st := s1) (by rw [hr1, h2]) (by rw [hr1, h5]) (by omega)
      have hv : (Expr.bin .add (.load (rAddr 5)) (.const 1)).eval w s1 = some (R b + 1) := by
        have : R b + 1 < 2 ^ w := by omega
        rw [eval_bin_some lRb1 (show (Expr.const 1).eval w s1 = some 1 by simp [Expr.eval, b1])
          (by simpa [BinOp.eval] using this)]; rfl
      refine triple_conseq (triple_seq t1 (X_condT' hg2 one_ne_zero (X_store' ra5' hv)))
        (fun _ h => h) ?_ (by simp [Expr.size, rAddr, pAddr])
      rintro o st ⟨ho, rfl⟩
      refine ⟨ho, hr1, fun c hc => ?_, ?_, ?_⟩
      · simp only; rw [Function.update_of_ne (by omega)]; exact hlo1 c hc
      · simp only; rw [PF_store_odd, hP1, hl]; rfl
      · simp only; rw [RF_store_odd, hR1, hl]; simp [link1, heq]
    · have hg2 : (Expr.bin .eq (.load (rAddr 9)) (.load (rAddr 5))).eval w s1 = some 0 := by
        rw [eval_bin_some lRa1 lRb1 (by simp [BinOp.eval, heq, b0])]; simp [BinOp.eval, heq]
      refine triple_conseq (triple_seq t1 (X_condF' hg2 X_nop')) (fun _ h => h) ?_
        (by simp [Expr.size, rAddr, pAddr])
      rintro o st ⟨ho, rfl⟩
      refine ⟨ho, hr1, hlo1, ?_, ?_⟩
      · rw [hP1, hl]; rfl
      · rw [hR1, hl]; simp [link1, heq]

end LinkM

/-! ### Union and find operations -/

/-- `union x y` (arguments in registers `4`, `8`): find `x`, keep its root in register `9`, find
`y`, link the two roots if they differ. -/
def unionProg : Stmt :=
  .seq findProg (.seq (.assign 9 (.reg 5)) (.seq (.assign 4 (.reg 8))
    (.seq findProg (.cond (.bin .eq (.reg 9) (.reg 5)) .nop linkProg))))

/-- Postcondition of an operation: the memory below `B` and registers `2, 10, 11, …` are kept,
and the forest in memory is `S'`. -/
def OpPost (B : ℕ) (st0 : State) (S' : (ℕ → ℕ) × (ℕ → ℕ)) (o : Outcome) (st : State) : Prop :=
  o = .normal ∧ (∀ q, (q = 2 ∨ 10 ≤ q) → st.regs q = st0.regs q) ∧
    (∀ c < B, st.mem c = st0.mem c) ∧ PF st.mem B = S'.1 ∧ RF st.mem B = S'.2

section Ops

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n B : ℕ} {D : ℕ → Finset ℕ}

/-- **A find operation on the machine.** -/
theorem findOp_triple {st0 : State} {x : ℕ} (I : Inv n (PF st0.mem B) (RF st0.mem B) D)
    (hx : x < n) (h2 : st0.regs 2 = B) (h4 : st0.regs 4 = x) (hW : B + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = st0) findProg
      (OpPost B st0 (step n (PF st0.mem B, RF st0.mem B) (.find x)))
      (42 * opCost n (PF st0.mem B, RF st0.mem B) (.find x) + 130) := by
  refine triple_conseq (findProg_triple I hx h2 h4 hW) (fun _ h => h) ?_ (by simp [opCost])
  rintro o st ⟨ho, hk, -, hlo, hR, hP⟩
  exact ⟨ho, fun q hq => hk q (by omega) (by omega) (by omega), hlo, hP, hR⟩

/-- **A union operation on the machine.** -/
theorem unionProg_triple {st0 : State} {x y : ℕ} (I : Inv n (PF st0.mem B) (RF st0.mem B) D)
    (hx : x < n) (hy : y < n) (h2 : st0.regs 2 = B) (h4 : st0.regs 4 = x) (h8 : st0.regs 8 = y)
    (hW : B + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = st0) unionProg
      (OpPost B st0 (step n (PF st0.mem B, RF st0.mem B) (.union x y)))
      (42 * opCost n (PF st0.mem B, RF st0.mem B) (.union x y) + 130) := by
  obtain ⟨P, hP⟩ : ∃ P, PF st0.mem B = P := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, RF st0.mem B = R := ⟨_, rfl⟩
  have V := I.toValid
  rw [hP, hR] at V
  have I1 := inv_find I hx
  rw [hP, hR] at I1
  have V1 := I1.toValid
  have I2 := inv_find I1 hy
  have V2 := I2.toValid
  have f1 := findProg_triple (p := p) (ω := ω) I hx h2 h4 hW
  rw [hP, hR] at f1
  simp only [hP, hR, opCost]
  refine triple_cost_mono (triple_seq
    (B₂ := 2 + 2 + (42 * (path n (comp n P x) y).length + 24) + 66 + 3) f1
    (X_of' fun st1 ⟨hk1, h51, hlo1, hR1, hP1⟩ => ?_)) (by omega)
  -- the two assignments
  have e9 : (Expr.reg 5).eval w st1 = some (rt n P x) := by simp [Expr.eval, h51]
  obtain ⟨s2, hs2⟩ : ∃ s : State, s = { st1 with regs := Function.update st1.regs 9 (rt n P x) } :=
    ⟨_, rfl⟩
  have e4 : (Expr.reg 8).eval w s2 = some y := by
    rw [hs2]; simp [Expr.eval, hk1 8 (by decide) (by decide) (by decide), h8]
  obtain ⟨s3, hs3⟩ : ∃ s : State, s = { s2 with regs := Function.update s2.regs 4 y } := ⟨_, rfl⟩
  have t9 := X_assign' (p := p) (ω := ω) (r := 9) e9
  rw [← hs2] at t9
  have t4 := X_assign' (p := p) (ω := ω) (r := 4) e4
  rw [← hs3] at t4
  have hreg3 : ∀ q, q ≠ 4 → q ≠ 9 → s3.regs q = st1.regs q := by
    intro q h4' h9'; rw [hs3, hs2]; simp [Function.update_of_ne h4', Function.update_of_ne h9']
  have hm3 : s3.mem = st1.mem := by rw [hs3, hs2]
  have h23 : s3.regs 2 = B := by
    rw [hreg3 2 (by decide) (by decide), hk1 2 (by decide) (by decide) (by decide), h2]
  have h43 : s3.regs 4 = y := by rw [hs3]; simp
  have h93 : s3.regs 9 = rt n P x := by rw [hs3, hs2]; simp
  have I3 : Inv n (PF s3.mem B) (RF s3.mem B) D := by rw [hm3, hP1, hR1]; exact I1
  have f2 := findProg_triple (p := p) (ω := ω) I3 hy h23 h43 hW
  rw [hm3, hP1, hR1] at f2
  refine triple_cost_mono (triple_seq t9 (triple_seq t4 (triple_seq (B₂ := 66) f2
    (X_of' fun st4 ⟨hk4, h54, hlo4, hR4, hP4⟩ => ?_)))) (by simp [Expr.size]; omega)
  rw [rt_comp V hx y hy] at h54
  have h94 : st4.regs 9 = rt n P x := by rw [hk4 9 (by decide) (by decide) (by decide), h93]
  have hab_iff : (Expr.bin .eq (.reg 9) (.reg 5)).eval w st4 =
      some (if rt n P x = rt n P y then 1 else 0) := by
    have b1 : (1 : ℕ) < 2 ^ w := by omega
    have b0 : (0 : ℕ) < 2 ^ w := by omega
    by_cases h : rt n P x = rt n P y <;> simp [Expr.eval, BinOp.eval, h94, h54, h, b1, b0]
  have hfr : ∀ q, (q = 2 ∨ 10 ≤ q) → st4.regs q = st0.regs q := by
    intro q hq
    rw [hk4 q (by omega) (by omega) (by omega), hreg3 q (by omega) (by omega),
      hk1 q (by omega) (by omega) (by omega)]
  have hlo : ∀ c < B, st4.mem c = st0.mem c := by
    intro c hc; rw [hlo4 c hc, hlo1 c hc]
  by_cases hab : rt n P x = rt n P y
  · simp only [hab, ↓reduceIte] at hab_iff
    refine triple_cost_mono (triple_conseq (X_condT' hab_iff one_ne_zero X_nop') (fun _ h => h) ?_
      le_rfl) (by simp [Expr.size])
    rintro o st ⟨ho, rfl⟩
    refine ⟨ho, hfr, hlo, ?_, ?_⟩
    · rw [hP4]; simp [step, hab]
    · rw [hR4]; simp [step, hab]
  · simp only [hab, ↓reduceIte] at hab_iff
    have hl := linkProg_triple (p := p) (ω := ω) (st0 := st4) (by rw [hP4, hR4]; exact V2)
      (rt_lt V hx) (rt_lt V hy) (by rw [hfr 2 (Or.inl rfl), h2]) h94 h54 hW
    refine triple_cost_mono (triple_conseq (X_condF' hab_iff hl) (fun _ h => h) ?_ le_rfl)
      (by simp [Expr.size])
    rintro o st ⟨ho, hreg, hlo', hPl, hRl⟩
    refine ⟨ho, fun q hq => by rw [hreg, hfr q hq], fun c hc => by rw [hlo' c hc, hlo c hc], ?_, ?_⟩
    · rw [hPl, hP4, hR4]; simp [step, hab]
    · rw [hRl, hP4, hR4]; simp [step, hab]

end Ops

/-! ### A loop rule with iteration-dependent cost -/

section LoopVar

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- As `triple_loop`, but the body run with `k + 1` iterations remaining costs at most `b k`
(the rule of `LCAProgram.triple_loop_var`, restated to keep this file's imports small). -/
theorem triple_loop_var' {I : ℕ → State → Prop} {e : Expr} {body : Stmt} {b : ℕ → ℕ}
    (hgo : ∀ k st, I (k + 1) st → ∃ v, e.eval w st = some v ∧ v ≠ 0)
    (hstop : ∀ st, I 0 st → e.eval w st = some 0)
    (hbody : ∀ k, Triple w p ω (I (k + 1)) body (fun o st => o = .normal ∧ I k st) (b k))
    (k : ℕ) :
    Triple w p ω (I k) (.loop e body) (fun o st => o = .normal ∧ I 0 st)
      (∑ j ∈ range k, (b j + e.size + 1) + e.size + 1) := by
  induction k with
  | zero =>
    intro st hI
    exact ⟨1, .normal, st, e.size + 1, exec_loop_exit (hstop st hI), ⟨rfl, hI⟩, by simp⟩
  | succ k ih =>
    intro st hI
    obtain ⟨v, hv, hv0⟩ := hgo k st hI
    obtain ⟨n₁, o₁, st₁, c₁, he₁, ⟨rfl, hI₁⟩, hc₁⟩ := hbody k st hI
    obtain ⟨n₂, o₂, st₂, c₂, he₂, hQ, hc₂⟩ := ih st₁ hI₁
    refine ⟨max n₁ n₂ + 1, o₂, st₂, e.size + c₁ + c₂ + 1,
      exec_loop_iter hv hv0 (exec_mono (le_max_left _ _) he₁) (exec_mono (le_max_right _ _) he₂),
      hQ, ?_⟩
    rw [sum_range_succ]
    omega

end LoopVar

/-! ### The whole structure: initialisation and a sequence of operations -/

/-- Initialise `P[z] := z`, `R[z] := 0` for `z < n` (register `0 = n`, counter `10`). -/
def initLoop : Stmt :=
  .loop (.bin .lt (.reg 10) (.reg 0))
    (.seq (.store (pAddr 10) (.reg 10)) (.seq (.store (rAddr 10) (.const 0))
      (.assign 10 (.bin .add (.reg 10) (.const 1)))))

/-- Address `Bo + 3i` of operation `i` (register `13 = Bo`, `10 = i`). -/
def addrE : Expr := .bin .add (.reg 13) (.bin .add (.reg 10) (.bin .add (.reg 10) (.reg 10)))

/-- Run operation `i`: read its tag and arguments, dispatch, advance. -/
def opBody : Stmt :=
  .seq (.assign 12 addrE) (.seq (.assign 4 (.load (.bin .add (.reg 12) (.const 1))))
    (.seq (.assign 8 (.load (.bin .add (.reg 12) (.const 2))))
      (.seq (.cond (.load (.reg 12)) unionProg findProg)
        (.assign 10 (.bin .add (.reg 10) (.const 1))))))

/-- Run all `q` operations (register `11 = q`). -/
def opsLoop : Stmt := .loop (.bin .lt (.reg 10) (.reg 11)) opBody

/-- The whole program. -/
def ufProg : Stmt :=
  .seq (.assign 10 (.const 0)) (.seq initLoop (.seq (.assign 10 (.const 0)) opsLoop))

/-- Encoding of an operation as `(tag, x, y)`. -/
def enc : Op → ℕ × ℕ × ℕ
  | .find x => (0, x, 0)
  | .union x y => (1, x, y)

/-- The operation list at word addresses `Bo + 3i, Bo + 3i + 1, Bo + 3i + 2`. -/
def OpsIn (M : ℕ → ℕ) (Bo : ℕ) (ops : List Op) : Prop :=
  ∀ i < ops.length, M (Bo + (i + (i + i))) = (enc (ops.getD i (.find 0))).1 ∧
    M (Bo + (i + (i + i)) + 1) = (enc (ops.getD i (.find 0))).2.1 ∧
    M (Bo + (i + (i + i)) + 2) = (enc (ops.getD i (.find 0))).2.2

section Driver

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n B : ℕ}

/-- Invariant of the initialisation with `k` elements left. -/
def II (n B : ℕ) (sta : State) (k : ℕ) (st : State) : Prop :=
  k ≤ n ∧ st.regs 10 = n - k ∧ (∀ q, q ≠ 10 → st.regs q = sta.regs q) ∧
    (∀ c < B, st.mem c = sta.mem c) ∧ ∀ z < n - k, PF st.mem B z = z ∧ RF st.mem B z = 0

theorem initLoop_triple {sta : State} (h0 : sta.regs 0 = n) (h2 : sta.regs 2 = B)
    (h10 : sta.regs 10 = 0) (hW : B + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = sta) initLoop
      (fun o st => o = .normal ∧ (∀ q, q ≠ 10 → st.regs q = sta.regs q) ∧
        (∀ c < B, st.mem c = sta.mem c) ∧ Single n (PF st.mem B, RF st.mem B))
      (26 * n + 4) := by
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have b0 : (0 : ℕ) < 2 ^ w := by omega
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := II n B sta)
    (e := .bin .lt (.reg 10) (.reg 0)) (b := 22)
    (body := .seq (.store (pAddr 10) (.reg 10)) (.seq (.store (rAddr 10) (.const 0))
      (.assign 10 (.bin .add (.reg 10) (.const 1)))))
    (fun k st ⟨hk, h10', hr, _, _⟩ => by
      have : st.regs 0 = n := by rw [hr 0 (by decide), h0]
      have hlt : st.regs 10 < st.regs 0 := by omega
      exact ⟨1, by simp [Expr.eval, BinOp.eval, hlt, b1], one_ne_zero⟩)
    (fun st ⟨hk, h10', hr, _, _⟩ => by
      have : st.regs 0 = n := by rw [hr 0 (by decide), h0]
      have hlt : ¬ st.regs 10 < st.regs 0 := by omega
      simp [Expr.eval, BinOp.eval, hlt, b0])
    (fun k => X_of' fun st ⟨hk, h10', hr, hlo, hz⟩ => by
      set i := n - (k + 1) with hi
      have hin : i < n := by omega
      have h2' : st.regs 2 = B := by rw [hr 2 (by decide), h2]
      have pa := pAddr_eval (w := w) h2' h10' (by omega)
      obtain ⟨s1, hs1⟩ : ∃ s : State,
          s = { st with mem := Function.update st.mem (B + (i + i)) i, touched := st.touch (B + (i + i)) } :=
        ⟨_, rfl⟩
      have t1 := X_store' (p := p) (ω := ω) (e := .reg 10) pa (v := i) (by simp [Expr.eval, h10'])
      rw [← hs1] at t1
      have ra := rAddr_eval (w := w) (st := s1) (by subst hs1; exact h2') (by subst hs1; exact h10')
        (by omega)
      obtain ⟨s2, hs2⟩ : ∃ s : State,
          s = { s1 with mem := Function.update s1.mem (B + (i + i) + 1) 0, touched := s1.touch (B + (i + i) + 1) } :=
        ⟨_, rfl⟩
      have t2 := X_store' (p := p) (ω := ω) (e := .const 0) ra (v := 0) (by simp [Expr.eval, b0])
      rw [← hs2] at t2
      have e3 : (Expr.bin .add (.reg 10) (.const 1)).eval w s2 = some (i + 1) := by
        have : i + 1 < 2 ^ w := by omega
        rw [hs2, hs1]; simp [Expr.eval, BinOp.eval, h10', this, b1]
      refine triple_conseq (triple_seq t1 (triple_seq t2 (X_assign' (r := 10) e3))) (fun _ h => h)
        ?_ (by simp [Expr.size, rAddr, pAddr])
      rintro o st' ⟨ho, rfl⟩
      subst hs2 hs1
      refine ⟨ho, by omega, by simp; omega, fun q hq => ?_, fun c hc => ?_, fun z hz' => ?_⟩
      · simp [Function.update_of_ne hq]; exact hr q hq
      · simp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hlo c hc
      · simp only
        rw [PF_store_odd, PF_store_even, RF_store_odd, RF_store_even]
        by_cases hzi : z = i
        · subst hzi; simp
        · rw [Function.update_of_ne hzi, Function.update_of_ne hzi]
          exact hz z (by omega))
    n
  refine triple_cost_mono (triple_conseq hloop (fun st h => ?_) ?_ le_rfl)
    (by simp [Expr.size]; omega)
  · subst h
    exact ⟨le_rfl, by simp [h10], fun _ _ => rfl, fun _ _ => rfl, fun z hz => by omega⟩
  · rintro o st ⟨ho, -, -, hr, hlo, hz⟩
    exact ⟨ho, hr, hlo, fun z hz' => hz z (by omega)⟩

/-- Invariant of the operation loop with `k` operations left (`S0` the initial forest). -/
def OI (n B : ℕ) (ops : List Op) (S0 : (ℕ → ℕ) × (ℕ → ℕ)) (stb : State) (k : ℕ)
    (st : State) : Prop :=
  k ≤ ops.length ∧ st.regs 10 = ops.length - k ∧ st.regs 2 = stb.regs 2 ∧
    st.regs 11 = stb.regs 11 ∧ st.regs 13 = stb.regs 13 ∧ (∀ c < B, st.mem c = stb.mem c) ∧
    PF st.mem B = (runOps n S0 (ops.take (ops.length - k))).1 ∧
    RF st.mem B = (runOps n S0 (ops.take (ops.length - k))).2

lemma load_eval {st : State} {e : Expr} {a : ℕ} (h : e.eval w st = some a) :
    (Expr.load e).eval w st = some (st.mem a) := by
  show Option.map st.mem (e.eval w st) = _
  rw [h]; rfl

theorem opsLoop_triple {stb : State} {Bo : ℕ} {ops : List Op}
    (hS : Single n (PF stb.mem B, RF stb.mem B))
    (hops : ∀ op ∈ ops, OpOK n op) (h2 : stb.regs 2 = B) (h10 : stb.regs 10 = 0)
    (h11 : stb.regs 11 = ops.length) (h13 : stb.regs 13 = Bo) (hin : OpsIn stb.mem Bo ops)
    (hBo : Bo + 3 * ops.length ≤ B) (hW : B + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = stb) opsLoop
      (fun o st => o = .normal ∧ (∀ c < B, st.mem c = stb.mem c) ∧
        PF st.mem B = (runOps n (PF stb.mem B, RF stb.mem B) ops).1 ∧
        RF st.mem B = (runOps n (PF stb.mem B, RF stb.mem B) ops).2)
      (42 * totalCost n (PF stb.mem B, RF stb.mem B) ops + 164 * ops.length + 4) := by
  obtain ⟨S0, hS0⟩ : ∃ S0 : (ℕ → ℕ) × (ℕ → ℕ), S0 = (PF stb.mem B, RF stb.mem B) := ⟨_, rfl⟩
  rw [← hS0] at hS ⊢
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have b0 : (0 : ℕ) < 2 ^ w := by omega
  have hloop := triple_loop_var' (w := w) (p := p) (ω := ω) (I := OI n B ops S0 stb)
    (e := .bin .lt (.reg 10) (.reg 11)) (body := opBody)
    (b := fun k => 42 * opCost n (runOps n S0 (ops.take (ops.length - (k + 1))))
      (ops.getD (ops.length - (k + 1)) (.find 0)) + 160)
    (fun k st ⟨hk, h10', _, h11', _⟩ => by
      have h11'' : st.regs 11 = ops.length := by rw [h11', h11]
      have hlt : st.regs 10 < st.regs 11 := by omega
      exact ⟨1, by simp [Expr.eval, BinOp.eval, hlt, b1], one_ne_zero⟩)
    (fun st ⟨hk, h10', _, h11', _⟩ => by
      have h11'' : st.regs 11 = ops.length := by rw [h11', h11]
      have hlt : ¬ st.regs 10 < st.regs 11 := by omega
      simp [Expr.eval, BinOp.eval, hlt, b0])
    (fun k => X_of' fun st ⟨hk, h10', h2', h11', h13', hlo, hP, hR⟩ => by
      obtain ⟨i, hi⟩ : ∃ i, i = ops.length - (k + 1) := ⟨_, rfl⟩
      rw [← hi]
      rw [← hi] at h10'
      have hiq : i < ops.length := by omega
      have hiq' : ops.length - k = i + 1 := by omega
      rw [h2] at h2'
      rw [h13] at h13'
      rw [show ops.length - (k + 1) = i by omega] at hP hR
      have hmem : ops.getD i (.find 0) ∈ ops := by
        rw [List.getD_eq_getElem _ _ hiq]; exact List.getElem_mem _
      have hok := hops _ hmem
      obtain ⟨et, ex, ey⟩ := hin i hiq
      have hA : Bo + (i + (i + i)) + 2 < B := by omega
      -- read the operation
      have ea : addrE.eval w st = some (Bo + (i + (i + i))) := by
        have e1 : Bo + (i + (i + i)) < 2 ^ w := by omega
        have e2 : i + (i + i) < 2 ^ w := by omega
        have e3 : i + i < 2 ^ w := by omega
        simp [addrE, Expr.eval, BinOp.eval, h13', h10', e1, e2, e3]
      obtain ⟨s1, hs1⟩ : ∃ s : State,
          s = { st with regs := Function.update st.regs 12 (Bo + (i + (i + i))) } := ⟨_, rfl⟩
      have t1 := X_assign' (p := p) (ω := ω) (r := 12) ea
      rw [← hs1] at t1
      have rd : ∀ (s : State) (j : ℕ), s.mem = st.mem → s.regs 12 = Bo + (i + (i + i)) →
          j ≤ 2 → (Expr.load (.bin .add (.reg 12) (.const j))).eval w s =
            some (stb.mem (Bo + (i + (i + i)) + j)) := by
        intro s j hm h12 hj
        have e1 : Bo + (i + (i + i)) + j < 2 ^ w := by omega
        have e2 : j < 2 ^ w := by omega
        have ha : (Expr.bin .add (.reg 12) (.const j)).eval w s = some (Bo + (i + (i + i)) + j) := by
          simp [Expr.eval, BinOp.eval, h12, e1, e2]
        rw [load_eval ha, hm, hlo _ (by omega)]
      have r1 := rd s1 1 (by rw [hs1]) (by rw [hs1]; simp) (by omega)
      obtain ⟨s2, hs2⟩ : ∃ s : State,
          s = { s1 with regs := Function.update s1.regs 4 (stb.mem (Bo + (i + (i + i)) + 1)) } :=
        ⟨_, rfl⟩
      have t2 := X_assign' (p := p) (ω := ω) (r := 4) r1
      rw [← hs2] at t2
      have r2 := rd s2 2 (by rw [hs2, hs1]) (by rw [hs2, hs1]; simp) (by omega)
      obtain ⟨s3, hs3⟩ : ∃ s : State,
          s = { s2 with regs := Function.update s2.regs 8 (stb.mem (Bo + (i + (i + i)) + 2)) } :=
        ⟨_, rfl⟩
      have t3 := X_assign' (p := p) (ω := ω) (r := 8) r2
      rw [← hs3] at t3
      have hm3 : s3.mem = st.mem := by rw [hs3, hs2, hs1]
      have hreg3 : ∀ r, r ≠ 4 → r ≠ 8 → r ≠ 12 → s3.regs r = st.regs r := by
        intro r a b c
        rw [hs3, hs2, hs1]
        simp [Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c]
      have h43 : s3.regs 4 = stb.mem (Bo + (i + (i + i)) + 1) := by rw [hs3, hs2]; simp
      have h83 : s3.regs 8 = stb.mem (Bo + (i + (i + i)) + 2) := by rw [hs3]; simp
      have h123 : s3.regs 12 = Bo + (i + (i + i)) := by rw [hs3, hs2, hs1]; simp
      have h23 : s3.regs 2 = B := by rw [hreg3 2 (by decide) (by decide) (by decide), h2']
      -- the current forest
      have hopsT : ∀ o ∈ ops.take i, OpOK n o := fun o ho => hops o (List.mem_of_mem_take ho)
      obtain ⟨D, I⟩ := (run_spec (ops.take i) S0.1 S0.2 _ (inv_single hS) hopsT).1
      have hcur : (PF s3.mem B, RF s3.mem B) = runOps n S0 (ops.take i) := by
        rw [hm3, hP, hR]
      have I3 : Inv n (PF s3.mem B) (RF s3.mem B) D := by
        have h := I
        simp only [Prod.mk.eta] at h
        rw [← hcur] at h
        exact h
      have hnext : runOps n S0 (ops.take (i + 1)) =
          step n (runOps n S0 (ops.take i)) (ops.getD i (.find 0)) := by
        rw [List.take_succ_eq_append_getElem hiq, runOps_snoc, List.getD_eq_getElem _ _ hiq]
      have htag : (Expr.load (.reg 12)).eval w s3 = some (enc (ops.getD i (.find 0))).1 := by
        rw [load_eval (a := Bo + (i + (i + i))) (by simp [Expr.eval, h123]), hm3,
          hlo _ (by omega), et]
      -- the final increment
      have fin : ∀ st4 : State, OpPost B s3 (step n (PF s3.mem B, RF s3.mem B)
          (ops.getD i (.find 0))) .normal st4 →
          Triple w p ω (· = st4) (.assign 10 (.bin .add (.reg 10) (.const 1)))
            (fun o st => o = .normal ∧ OI n B ops S0 stb k st) 4 := by
        rintro st4 ⟨-, hk4, hlo4, hP4, hR4⟩
        have h104 : st4.regs 10 = i := by
          rw [hk4 10 (by omega), hreg3 10 (by decide) (by decide) (by decide), h10']
        have einc : (Expr.bin .add (.reg 10) (.const 1)).eval w st4 = some (i + 1) := by
          have : i + 1 < 2 ^ w := by omega
          simp [Expr.eval, BinOp.eval, h104, this, b1]
        refine triple_conseq (X_assign' einc) (fun _ h => h) ?_ (by simp [Expr.size])
        rintro o st ⟨ho, rfl⟩
        refine ⟨ho, by omega, by simp; omega, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_⟩
        · simp only [Function.update_of_ne (show (2 : ℕ) ≠ 10 by decide)]
          rw [hk4 2 (Or.inl rfl), hreg3 2 (by decide) (by decide) (by decide), h2', h2]
        · simp only [Function.update_of_ne (show (11 : ℕ) ≠ 10 by decide)]
          rw [hk4 11 (by omega), hreg3 11 (by decide) (by decide) (by decide), h11']
        · simp only [Function.update_of_ne (show (13 : ℕ) ≠ 10 by decide)]
          rw [hk4 13 (by omega), hreg3 13 (by decide) (by decide) (by decide), h13', h13]
        · simp only; rw [hlo4 c hc, hm3, hlo c hc]
        · simp only; rw [hP4, hiq', hnext, hcur]
        · simp only; rw [hR4, hiq', hnext, hcur]
      -- dispatch
      have hcost : opCost n (PF s3.mem B, RF s3.mem B) (ops.getD i (.find 0)) =
          opCost n (runOps n S0 (ops.take i)) (ops.getD i (.find 0)) := by rw [hcur]
      refine triple_cost_mono (triple_seq t1 (triple_seq t2 (triple_seq t3
        (triple_seq (B₁ := 2 + (42 * opCost n (runOps n S0 (ops.take i))
          (ops.getD i (.find 0)) + 130) + 1) ?_ (X_of' fin))))) (by simp [Expr.size, addrE]; omega)
      rw [← hcost]
      cases hop : ops.getD i (.find 0) with
      | find x =>
        rw [hop] at htag hok
        have hx : x < n := hok
        have h4 : s3.regs 4 = x := by rw [h43, ex, hop]; rfl
        exact X_condF' (by simpa [enc] using htag) (triple_conseq (findOp_triple I3 hx h23 h4 hW)
          (fun _ h => h) (fun o st h => ⟨h.1, h.1 ▸ h⟩) le_rfl)
      | union x y =>
        rw [hop] at htag hok
        obtain ⟨hx, hy⟩ : x < n ∧ y < n := hok
        have h4 : s3.regs 4 = x := by rw [h43, ex, hop]; rfl
        have h8 : s3.regs 8 = y := by rw [h83, ey, hop]; rfl
        exact X_condT' (by simpa [enc] using htag) one_ne_zero
          (triple_conseq (unionProg_triple I3 hx hy h23 h4 h8 hW) (fun _ h => h)
            (fun o st h => ⟨h.1, h.1 ▸ h⟩) le_rfl))
    ops.length
  refine triple_cost_mono (triple_conseq hloop (fun st h => ?_) ?_ le_rfl) ?_
  · subst h
    refine ⟨le_rfl, by simp [h10], rfl, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩ <;> simp [runOps, hS0]
  · rintro o st ⟨ho, -, -, -, -, -, hlo, hP, hR⟩
    refine ⟨ho, hlo, ?_, ?_⟩
    · rw [hP]; simp
    · rw [hR]; simp
  · have hs : (Expr.bin BinOp.lt (Expr.reg 10) (Expr.reg 11)).size = 3 := rfl
    rw [hs]
    have hf := sum_range_reflect (fun j => opCost n (runOps n S0 (ops.take j))
      (ops.getD j (.find 0))) ops.length
    have h1 : ∀ j ∈ range ops.length,
        42 * opCost n (runOps n S0 (ops.take (ops.length - (j + 1))))
          (ops.getD (ops.length - (j + 1)) (.find 0)) + 160 + 3 + 1 =
        42 * opCost n (runOps n S0 (ops.take (ops.length - 1 - j)))
          (ops.getD (ops.length - 1 - j) (.find 0)) + 164 := by
      intro j _
      rw [show ops.length - (j + 1) = ops.length - 1 - j by omega]
    rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, hf, sum_const, card_range, smul_eq_mul,
      totalCost_eq_sum]
    omega

/-- **Union–find with union by rank and path compression on the machine.** From a state with
`n` in register `0`, the forest base `B` in register `2`, `q` operations encoded at `Bo` (below
`B`) with `q` in register `11` and `Bo` in register `13`, the program `ufProg` initialises the
singleton forest on `[0, n)` and runs the operations. It halts normally with
* the memory below `B` unchanged;
* the forest in memory satisfying the union-by-rank invariant;
* `rt z = rt w` in the final forest iff `z, w` are related by the equivalence closure of the
  united pairs (for `z, w < n`);

at cost at most `42 (#finds + 2n)(G n + 1) + 164 q + 26 n + 15`, where `#finds = nF ops ≤ 2q`
and `G n ≤ s(n) ≤ log* n + 1` (`G_le_depth`, `depth_le_logStar_add_one`). -/
theorem ufProg_triple {st0 : State} {Bo : ℕ} {ops : List Op} (hops : ∀ op ∈ ops, OpOK n op)
    (h0 : st0.regs 0 = n) (h2 : st0.regs 2 = B) (h11 : st0.regs 11 = ops.length)
    (h13 : st0.regs 13 = Bo) (hin : OpsIn st0.mem Bo ops) (hBo : Bo + 3 * ops.length ≤ B)
    (hW : B + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = st0) ufProg
      (fun o st => o = .normal ∧ (∀ c < B, st.mem c = st0.mem c) ∧
        (∃ D, Inv n (PF st.mem B) (RF st.mem B) D) ∧
        ∀ z < n, ∀ y < n, rt n (PF st.mem B) z = rt n (PF st.mem B) y ↔
          Relation.EqvGen (united ops) z y)
      (42 * ((nF ops + 2 * n) * (G n + 1)) + 164 * ops.length + 26 * n + 15) := by
  have b0 : (0 : ℕ) < 2 ^ w := by omega
  have hc0 : (Expr.const 0).size = 1 := rfl
  obtain ⟨sa, hsa⟩ : ∃ s : State, s = { st0 with regs := Function.update st0.regs 10 0 } :=
    ⟨_, rfl⟩
  have ta := X_assign' (w := w) (p := p) (ω := ω) (st := st0) (r := 10) (e := .const 0) (v := 0)
    (by simp [Expr.eval, b0])
  rw [← hsa] at ta
  have hra : ∀ q, q ≠ 10 → sa.regs q = st0.regs q := by
    intro q hq; rw [hsa]; simp [Function.update_of_ne hq]
  have ti := initLoop_triple (p := p) (ω := ω) (sta := sa) (by rw [hra 0 (by decide), h0])
    (by rw [hra 2 (by decide), h2]) (by rw [hsa]; simp) hW
  refine triple_cost_mono (triple_seq ta (triple_seq (B₂ := 2 + (42 * ((nF ops + 2 * n) *
    (G n + 1)) + 164 * ops.length + 4) + 1) ti (X_of' fun stb' ⟨hrb, hlob, hSb⟩ => ?_)))
    (by omega)
  obtain ⟨stb, hstb⟩ : ∃ s : State, s = { stb' with regs := Function.update stb'.regs 10 0 } :=
    ⟨_, rfl⟩
  have tb := X_assign' (w := w) (p := p) (ω := ω) (st := stb') (r := 10) (e := .const 0) (v := 0)
    (by simp [Expr.eval, b0])
  rw [← hstb] at tb
  have hmb : stb.mem = stb'.mem := by rw [hstb]
  have hrb' : ∀ q, q ≠ 10 → stb.regs q = st0.regs q := by
    intro q hq; rw [hstb]; simp [Function.update_of_ne hq]; rw [hrb q hq, hra q hq]
  have hlo0 : ∀ c < B, stb.mem c = st0.mem c := by
    intro c hc; rw [hmb, hlob c hc, hsa]
  have hS : Single n (PF stb.mem B, RF stb.mem B) := by rw [hmb]; exact hSb
  have hin' : OpsIn stb.mem Bo ops := by
    intro i hi
    have h3 : Bo + (i + (i + i)) + 2 < B := by omega
    rw [hlo0 _ (by omega), hlo0 _ (by omega), hlo0 _ (by omega)]
    exact hin i hi
  have tl := opsLoop_triple (p := p) (ω := ω) hS hops (by rw [hrb' 2 (by decide), h2])
    (by rw [hstb]; simp) (by rw [hrb' 11 (by decide), h11]) (by rw [hrb' 13 (by decide), h13])
    hin' hBo hW
  obtain ⟨hI, hrel, hcost⟩ := runOps_spec_of hS ops hops
  refine triple_cost_mono (triple_seq tb (triple_conseq tl (fun _ h => h) ?_ le_rfl)) (by omega)
  rintro o st ⟨ho, hlo, hP, hR⟩
  have hst : (PF st.mem B, RF st.mem B) = runOps n (PF stb.mem B, RF stb.mem B) ops := by
    rw [hP, hR]
  refine ⟨ho, fun c hc => by rw [hlo c hc, hlo0 c hc], ?_, ?_⟩
  · obtain ⟨D, hD⟩ := hI
    refine ⟨D, ?_⟩
    have h := hD
    rw [← hst] at h
    exact h
  · intro z hz y hy
    rw [hP]
    exact hrel z hz y hy

end Driver

end ExactMinCut.Model.Programs.UFPC

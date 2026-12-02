import Mathlib
import ExactMinCut.Model.Logic
import ExactMinCut.Model.Programs.TreeDP
import ExactMinCut.Model.Programs.ConnectedComponents
import ExactMinCut.Graph.Matula

/-!
# A verified machine program: maximum-adjacency ordering (Matula's step)

Paper reference: §6.2 (the scale tests run Matula's 3-approximation, whose step is a maximum
adjacency (MA) ordering followed by contracting the pairs with `h_e > δ/3`; `Graph/Matula.lean`,
`Graph/MatulaRec.lean`, `Section06/Certificate.lean`).

**Input layout.** A multigraph `G` on `Fin n` with edges `Fin m`; edge `j`'s ends at word
addresses `2j, 2j+1` (`EdgesIn`), its capacity at real address `j`. Registers `0 = n`, `1 = m`,
`10 = VB`, `11 = OB` (word bases of the visited flags and positions), `12 = KB`, `13 = AB`,
`14 = LB` (real bases of keys, attachments and the recorded `ℓ_e`); `Lay.ok` keeps the regions
disjoint and inside a word.

**Programs.**
* `maProg` (naive MA ordering, `O(n² + nm)`): `n` rounds; each round scans all vertices for the
  unvisited one of largest key (opaque real comparison `rlt`, ties allowed), marks it visited,
  writes its position and its key (the attachment), then passes over all edges: for an edge
  joining it to an unvisited `y`, `ℓ_e := key[y]` and `key[y] := key[y] + c_e`.
* `degProg`: the weighted degree `c(δ({v}))` of every vertex (loops excluded, as `Crosses`
  demands) and their minimum `δ` in real register `0`.

**Results.**
* `maProg_correct`: `maProg` halts; the written positions `ordOf` form an injective order with
  values `< n` satisfying **`Section06.MAOrder`**; the attachment of each vertex is
  `Section06.key G ord (ord v) v`; and for a `Simple` graph the recorded value of every non-loop
  pair is the certificate's **`Section06.lo`** (so `h_e = ℓ_e + c_e` as in `matula_step_MA`).
  Cost `≤ n (44n + 94m + 52) + 20n + 15`. Proofs: the scan invariant `SInv`, the edge invariant
  `EInv`, the round invariant `RInv` (`rinv_next`), with `keyS_insert` relating the incremental
  key updates to the key of the enlarged scanned set.
* `degProg_triple`: `degProg` halts with `c(δ({v}))` at `DB + v` and real register `0` equal to
  `min_v c(δ({v}))`, attained; cost `≤ 38n + 54m + 40`.

**Not covered.** Matula's contraction step on the machine (labelling the components of the pairs
with `h_e > δ/3` and writing the contracted graph) and the recursion; the MA ordering here is the
naive `O(n² + nm)` scan, not a bucket/heap implementation.
-/

namespace ExactMinCut.Model.Programs.MAOrd

open Finset ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Section06

noncomputable section

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-! ### Keys relative to a scanned set -/

/-- The key of `v` relative to a scanned set `S`: the capacity from `v` to `S`. -/
def keyS (S : Finset (Fin n)) (v : Fin n) : ℝ :=
  ∑ f : Fin m, if ((G.ends f).1 = v ∧ (G.ends f).2 ∈ S) ∨ ((G.ends f).2 = v ∧ (G.ends f).1 ∈ S)
    then G.cap f else 0

/-- `f` joins `b` and `v`. -/
def Joins (b v : Fin n) (f : Fin m) : Prop := G.ends f = (b, v) ∨ G.ends f = (v, b)

instance (b v : Fin n) : DecidablePred (Joins G b v) := fun f => by
  unfold Joins; infer_instance

/-- Capacity of the first `j` edges joining `b` and `v`. -/
def joinSum (b v : Fin n) (j : ℕ) : ℝ :=
  ∑ f : Fin m, if Joins G b v f ∧ (f : ℕ) < j then G.cap f else 0

lemma joinSum_zero (b v : Fin n) : joinSum G b v 0 = 0 := by
  simp [joinSum]

lemma joinSum_succ (b v : Fin n) (j : ℕ) (hj : j < m) :
    joinSum G b v (j + 1) = joinSum G b v j +
      if Joins G b v ⟨j, hj⟩ then G.cap ⟨j, hj⟩ else 0 := by
  unfold joinSum
  have : ∀ f : Fin m, (if Joins G b v f ∧ (f : ℕ) < j + 1 then G.cap f else 0) =
      (if Joins G b v f ∧ (f : ℕ) < j then G.cap f else 0) +
        (if f = ⟨j, hj⟩ then (if Joins G b v ⟨j, hj⟩ then G.cap ⟨j, hj⟩ else 0) else 0) := by
    intro f
    by_cases hf : f = ⟨j, hj⟩
    · subst hf; simp
    · have hf' : (f : ℕ) ≠ j := fun h => hf (Fin.ext h)
      have : (f : ℕ) < j + 1 ↔ (f : ℕ) < j := by omega
      simp [hf, this]
  rw [Finset.sum_congr rfl (fun f _ => this f), Finset.sum_add_distrib]
  simp

lemma joinSum_full (b v : Fin n) :
    joinSum G b v m = ∑ f : Fin m, if Joins G b v f then G.cap f else 0 := by
  unfold joinSum
  exact Finset.sum_congr rfl (fun f _ => by simp [f.2])

/-- Adding a vertex `b ∉ S` to the scanned set adds the capacity between `b` and `v`. -/
lemma keyS_insert {S : Finset (Fin n)} {b v : Fin n} (hb : b ∉ S) (hv : v ∉ S) (hvb : v ≠ b) :
    keyS G (insert b S) v = keyS G S v + ∑ f : Fin m, if Joins G b v f then G.cap f else 0 := by
  unfold keyS
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rcases hG : G.ends f with ⟨x, y⟩
  simp only [Joins, hG, mem_insert, Prod.mk.injEq]
  by_cases h1 : x = v
  · subst h1
    by_cases h2 : y = b
    · subst h2; simp [hb, hvb, hvb.symm]
    · by_cases h3 : y ∈ S
      · have : ¬ (y = x ∧ (x = b ∨ x ∈ S)) := fun h => hv (h.1 ▸ h3)
        simp [h2, h3, hvb]
      · by_cases h4 : y = x
        · subst h4; simp [hv, hvb]
        · simp [h2, h3, h4, hvb]
  · by_cases h2 : y = v
    · subst h2
      by_cases h3 : x = b
      · subst h3; simp [hb, hvb.symm, hvb]
      · by_cases h4 : x ∈ S
        · simp [h1, h3, h4]
        · simp [h1, h3, h4]
    · simp [h1, h2]

/-- `key` of the certificate is `keyS` of the set scanned before stage `i`. -/
lemma key_eq_keyS (ord : Fin n → ℕ) (i : ℕ) (v : Fin n) :
    Section06.key G ord i v = keyS G (univ.filter fun u => ord u < i) v := by
  unfold key keyS ScannedNbr
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  simp

/-! ### The program -/

/-- `base + r` (two registers). -/
def at_ (base r : ℕ) : Expr := .bin .add (.reg base) (.reg r)

/-- `r := r + 1`. -/
def incr (r : ℕ) : Stmt := .assign r (.bin .add (.reg r) (.const 1))

/-- Record `v` as the best candidate. -/
def setB : Stmt := .seq (.assign 4 (.reg 3)) (.assign 5 (.const 1))

/-- The test of one scanned vertex `v` (register `3`): if `v` is unvisited and either no candidate
is recorded yet or `key[best] < key[v]`, then `best := v`. -/
def scanTest : Stmt :=
  .cond (.bin .eq (.load (at_ 10 3)) (.const 0))
    (.cond (.bin .eq (.reg 5) (.const 0)) setB
      (.cond (.rlt (.load (at_ 12 4)) (.load (at_ 12 3))) setB .nop))
    .nop

def scanBody : Stmt := .seq scanTest (incr 3)

/-- Scan all vertices for the unvisited vertex of largest key. -/
def scanLoop : Stmt := .loop (.bin .lt (.reg 3) (.reg 0)) scanBody

/-- `v := 0; have := 0; best := 0`. -/
def scanInit : Stmt :=
  .seq (.assign 3 (.const 0)) (.seq (.assign 5 (.const 0)) (.assign 4 (.const 0)))

/-- Mark `best` visited, give it position `t`, record its key as its attachment. -/
def mark : Stmt :=
  .seq (.store (at_ 10 4) (.const 1))
    (.seq (.store (at_ 11 4) (.reg 2)) (.rstore (at_ 13 4) (.load (at_ 12 4))))

/-- If edge `j`'s end in register `x` is `best` and its other end (register `y`) is unvisited:
`lo[j] := key[y]; key[y] := key[y] + c_j`. -/
def updEnd (x y : ℕ) : Stmt :=
  .cond (.bin .eq (.reg x) (.reg 4))
    (.cond (.bin .eq (.load (at_ 10 y)) (.const 0))
      (.seq (.rstore (at_ 14 6) (.load (at_ 12 y)))
        (.rstore (at_ 12 y) (.add (.load (at_ 12 y)) (.load (.reg 6)))))
      .nop)
    .nop

/-- One edge: `a := end₁(j)`, `b := end₂(j)`, the two updates, `j := j + 1`. -/
def edgeBody : Stmt :=
  .seq (.assign 7 (.load (.bin .add (.reg 6) (.reg 6))))
    (.seq (.assign 8 (.load (.bin .add (.bin .add (.reg 6) (.reg 6)) (.const 1))))
      (.seq (updEnd 7 8) (.seq (updEnd 8 7) (incr 6))))

def edgeLoop : Stmt := .loop (.bin .lt (.reg 6) (.reg 1)) edgeBody

/-- One round of the MA ordering. -/
def roundBody : Stmt :=
  .seq scanInit (.seq scanLoop (.seq mark (.seq (.assign 6 (.const 0)) (.seq edgeLoop (incr 2)))))

def roundLoop : Stmt := .loop (.bin .lt (.reg 2) (.reg 0)) roundBody

/-- Initialisation of one vertex: `vis[v] := 0; key[v] := 0`. -/
def initBody : Stmt :=
  .seq (.store (at_ 10 3) (.const 0)) (.seq (.rstore (at_ 12 3) .zero) (incr 3))

def initLoop : Stmt := .loop (.bin .lt (.reg 3) (.reg 0)) initBody

/-- **The MA-ordering program.** -/
def maProg : Stmt :=
  .seq (.assign 3 (.const 0)) (.seq initLoop (.seq (.assign 2 (.const 0)) roundLoop))

/-! ### Layout -/

/-- Base addresses: word memory `VB` (visited flags), `OB` (positions); real memory `KB` (keys),
`AB` (attachments), `LB` (`ℓ_e`). Capacities are at real addresses `0, …, m−1`. -/
structure Lay where
  VB : ℕ
  OB : ℕ
  KB : ℕ
  AB : ℕ
  LB : ℕ

variable (L : Lay)

/-- The address constraints (regions disjoint and inside a word). -/
def Lay.ok (n m w : ℕ) : Prop :=
  2 * m ≤ L.VB ∧ L.VB + n ≤ L.OB ∧ L.OB + n < 2 ^ w ∧ m ≤ L.KB ∧ L.KB + n ≤ L.AB ∧
    L.AB + n ≤ L.LB ∧ L.LB + m < 2 ^ w ∧ 0 < n

/-- The parameter registers. -/
def Regs (st : State) : Prop :=
  st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 10 = L.VB ∧ st.regs 11 = L.OB ∧ st.regs 12 = L.KB ∧
    st.regs 13 = L.AB ∧ st.regs 14 = L.LB

/-- The input data: edge ends and capacities. -/
def Data (st : State) : Prop := EdgesIn G st.mem ∧ ∀ j : Fin m, st.rmem j = G.cap j

/-! ### Exact-state helpers -/

section X

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem X_of {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : ∀ st, P st → Triple w p ω (· = st) s Q B) : Triple w p ω P s Q B :=
  fun st hP => h st hP st rfl

theorem X_assign {st : State} {r : ℕ} {e : Expr} {v : ℕ} (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.assign r e)
      (fun o st' => o = .normal ∧ st' = { st with regs := Function.update st.regs r v })
      (e.size + 1) :=
  triple_conseq (triple_assign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_store {st : State} {a e : Expr} {x v : ℕ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.store a e)
      (fun o st' => o = .normal ∧
        st' = { st with mem := Function.update st.mem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_store a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_rstore {st : State} {a : Expr} {e : RExpr} {x : ℕ} {v : ℝ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.rstore a e)
      (fun o st' => o = .normal ∧
        st' = { st with rmem := Function.update st.rmem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_rstore a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_seq {st st₁ : State} {s t : Stmt} {Q : Outcome → State → Prop} {B₁ B₂ : ℕ}
    (h₁ : Triple w p ω (· = st) s (fun o x => o = .normal ∧ x = st₁) B₁)
    (h₂ : Triple w p ω (· = st₁) t Q B₂) : Triple w p ω (· = st) (.seq s t) Q (B₁ + B₂ + 1) :=
  triple_seq h₁ h₂

theorem X_condT {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B v : ℕ}
    (he : e.eval w st = some v) (hv : v ≠ 0) (hs : Triple w p ω (· = st) s Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have ht : Triple w p ω (fun x => x = st ∧ e.eval w x = some 0) t Q 0 := by
    rintro x ⟨rfl, h0⟩; rw [he] at h0; exact absurd (Option.some_injective _ h0) hv
  have := triple_cond (Q := Q) (triple_conseq hs (fun x hx => hx.1) (fun _ _ h => h) le_rfl) ht
    (fun x hx => ⟨v, hx ▸ he⟩)
  simpa using this

theorem X_condF {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (he : e.eval w st = some 0) (ht : Triple w p ω (· = st) t Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have hs : Triple w p ω (fun x => x = st ∧ ∃ v, e.eval w x = some v ∧ v ≠ 0) s Q 0 := by
    rintro x ⟨rfl, v, hv, hv0⟩; rw [he] at hv; exact absurd (Option.some_injective _ hv).symm hv0
  have := triple_cond (Q := Q) hs (triple_conseq ht (fun x hx => hx.1) (fun _ _ h => h) le_rfl)
    (fun x hx => ⟨0, hx ▸ he⟩)
  simpa using this

theorem X_nop {st : State} :
    Triple w p ω (· = st) .nop (fun o x => o = .normal ∧ x = st) 1 :=
  triple_conseq (triple_nop _) (fun _ hx => ⟨rfl, hx⟩) (fun _ _ h => h) le_rfl

theorem X_fin {st st' : State} {s : Stmt} {Q : Outcome → State → Prop} {B B' : ℕ}
    (h : Triple w p ω (· = st) s (fun o x => o = .normal ∧ x = st') B) (hQ : Q .normal st')
    (hB : B ≤ B') : Triple w p ω (· = st) s Q B' :=
  triple_conseq h (fun _ h => h) (fun _ _ ⟨ho, hx⟩ => ho ▸ hx ▸ hQ) hB

end X

/-! ### The scan loop -/

/-- Scan invariant with `k` vertices left, relative to the state `st0` at the start of the scan. -/
def SInv (st0 : State) (k : ℕ) (st : State) : Prop :=
  st.mem = st0.mem ∧ st.rmem = st0.rmem ∧ (∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → st.regs r = st0.regs r) ∧
    st.regs 3 + k = n ∧ st.regs 4 < n ∧ (st.regs 5 = 0 ∨ st.regs 5 = 1) ∧
    (st.regs 5 = 0 → ∀ u : Fin n, (u : ℕ) < st.regs 3 → st0.mem (L.VB + u) ≠ 0) ∧
    (st.regs 5 = 1 → st0.mem (L.VB + st.regs 4) = 0 ∧
      ∀ u : Fin n, (u : ℕ) < st.regs 3 → st0.mem (L.VB + u) = 0 →
        st0.rmem (L.KB + u) ≤ st0.rmem (L.KB + st.regs 4))

section Scan

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable {L}

/-- One scan step. -/
lemma sinv_step {st0 st st' : State} {k : ℕ} (hI : SInv (n := n) L st0 (k + 1) st)
    (hmem : st'.mem = st.mem) (hrm : st'.rmem = st.rmem)
    (hr : ∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → st'.regs r = st.regs r)
    (h3 : st'.regs 3 = st.regs 3 + 1)
    (hcase : (st'.regs 4 = st.regs 4 ∧ st'.regs 5 = st.regs 5 ∧
        (st0.mem (L.VB + st.regs 3) ≠ 0 ∨
          (st.regs 5 = 1 ∧ st0.rmem (L.KB + st.regs 3) ≤ st0.rmem (L.KB + st.regs 4)))) ∨
      (st'.regs 4 = st.regs 3 ∧ st'.regs 5 = 1 ∧ st0.mem (L.VB + st.regs 3) = 0 ∧
        (st.regs 5 = 1 → st0.rmem (L.KB + st.regs 4) ≤ st0.rmem (L.KB + st.regs 3)))) :
    SInv (n := n) L st0 k st' := by
  obtain ⟨hm, hrr, hreg, hcnt, h4, h5, hno, hyes⟩ := hI
  have hv : st.regs 3 < n := by omega
  refine ⟨hmem.trans hm, hrm.trans hrr, fun r a b c => (hr r a b c).trans (hreg r a b c),
    by omega, ?_, ?_, ?_, ?_⟩
  · rcases hcase with ⟨e4, -, -⟩ | ⟨e4, -, -, -⟩ <;> rw [e4] <;> omega
  · rcases hcase with ⟨-, e5, -⟩ | ⟨-, e5, -, -⟩ <;> rw [e5] <;> [exact h5; exact Or.inr rfl]
  · intro h0 u hu
    rcases hcase with ⟨e4, e5, hc⟩ | ⟨e4, e5, hc, -⟩
    · rw [e5] at h0
      rw [h3] at hu
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · exact hno h0 u hu
      · rcases hc with hc | ⟨h1, -⟩
        · rw [hu]; exact hc
        · omega
    · omega
  · intro h1
    rw [h3]
    rcases hcase with ⟨e4, e5, hc⟩ | ⟨e4, e5, hc, hle⟩
    · rw [e5] at h1
      obtain ⟨hb, hall⟩ := hyes h1
      rw [e4]
      refine ⟨hb, fun u hu hu0 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · exact hall u hu hu0
      · rcases hc with hc | ⟨-, hc⟩
        · exact absurd (hu ▸ hu0) hc
        · rw [hu]; exact hc
    · rw [e4]
      refine ⟨hc, fun u hu hu0 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · rcases h5 with h5 | h5
        · exact absurd hu0 (hno h5 u hu)
        · exact (hyes h5).2 u hu hu0 |>.trans (hle h5)
      · rw [hu]

/-- **One scan step** (cost `≤ 40`). -/
theorem scanBody_triple {st0 : State} (h10 : st0.regs 10 = L.VB)
    (h12 : st0.regs 12 = L.KB) (hV : L.VB + n < 2 ^ w) (hK : L.KB + n < 2 ^ w) (k : ℕ) :
    Triple w p ω (SInv (n := n) L st0 (k + 1)) scanBody
      (fun o st => o = .normal ∧ SInv (n := n) L st0 k st) 40 := by
  refine X_of fun st hI => ?_
  have hI0 := hI
  obtain ⟨hm, hrr, hreg, hcnt, h4, h5, hno, hyes⟩ := hI
  obtain ⟨x, hx⟩ : ∃ x, st.regs 3 = x := ⟨_, rfl⟩
  have hxn : x < n := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hw1
    · exact h
  have hx1 : x + 1 < 2 ^ w := by omega
  have r10 : st.regs 10 = L.VB := (hreg 10 (by omega) (by omega) (by omega)).trans h10
  have r12 : st.regs 12 = L.KB := (hreg 12 (by omega) (by omega) (by omega)).trans h12
  have hVx : L.VB + x < 2 ^ w := by omega
  have hKx : L.KB + x < 2 ^ w := by omega
  have hKb : L.KB + st.regs 4 < 2 ^ w := by omega
  have mV : st.mem (L.VB + x) = st0.mem (L.VB + x) := by rw [hm]
  have rK : ∀ a, st.rmem a = st0.rmem a := fun a => by rw [hrr]
  have eV : (Expr.load (at_ 10 3)).eval w st = some (st.mem (L.VB + x)) := by
    simp [Expr.eval, BinOp.eval, at_, r10, hx, hVx]
  have eInc : (Expr.bin .add (.reg 3) (.const 1)).eval w st = some (x + 1) := by
    simp [Expr.eval, BinOp.eval, hx, hx1, hw1]
  have hinc : Triple w p ω (· = st) (incr 3) (fun o y => o = .normal ∧
      y = { st with regs := Function.update st.regs 3 (x + 1) }) 4 := by
    simpa [incr, Expr.size] using X_assign (w := w) (p := p) (ω := ω) (r := 3) eInc
  by_cases hv0 : st.mem (L.VB + x) = 0
  · have eT : (Expr.bin .eq (.load (at_ 10 3)) (.const 0)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, at_, r10, hx, hVx, hv0, hw1]
    -- after `best := v; have := 1`
    let stB : State := { st with regs := Function.update (Function.update st.regs 4 x) 5 1 }
    have hsetB : Triple w p ω (· = st) setB (fun o y => o = .normal ∧ y = stB) 5 := by
      have e1 : (Expr.reg 3).eval w st = some x := by simp [Expr.eval, hx]
      have e2 : (Expr.const 1).eval w { st with regs := Function.update st.regs 4 x } = some 1 := by
        simp [Expr.eval, hw1]
      have := X_seq (X_assign (w := w) (p := p) (ω := ω) (r := 4) e1) (X_assign (r := 5) e2)
      simpa [setB, Expr.size, stB] using this
    have eIncB : (Expr.bin .add (.reg 3) (.const 1)).eval w stB = some (x + 1) := by
      simp [stB, Expr.eval, BinOp.eval, hx, hx1, hw1]
    have hincB : Triple w p ω (· = stB) (incr 3) (fun o y => o = .normal ∧
        y = { stB with regs := Function.update stB.regs 3 (x + 1) }) 4 := by
      simpa [incr, Expr.size] using X_assign (w := w) (p := p) (ω := ω) (r := 3) eIncB
    have hSB : (st.regs 5 = 1 → st0.rmem (L.KB + st.regs 4) ≤ st0.rmem (L.KB + st.regs 3)) →
        SInv (n := n) L st0 k { stB with regs := Function.update stB.regs 3 (x + 1) } := by
      intro hle
      exact sinv_step hI0 rfl rfl (fun r a b c => by simp [stB, a, b, c])
        (by simp [stB, hx]) (Or.inr ⟨by simp [stB, hx], by simp [stB], by rw [hx, ← mV]; exact hv0,
          hle⟩)
    have hpathB : (st.regs 5 = 1 → st0.rmem (L.KB + st.regs 4) ≤ st0.rmem (L.KB + st.regs 3)) →
        Triple w p ω (· = st) (.seq setB (incr 3))
          (fun o st => o = .normal ∧ SInv (n := n) L st0 k st) 10 := fun hle =>
      X_fin (X_seq hsetB hincB) (⟨rfl, hSB hle⟩) le_rfl
    by_cases h50 : st.regs 5 = 0
    · have e5 : (Expr.bin .eq (.reg 5) (.const 0)).eval w st = some 1 := by
        simp [Expr.eval, BinOp.eval, h50, hw0.ne']
      -- unfold the body
      have : Triple w p ω (· = st) scanBody _ _ :=
        X_seq (X_condT eT one_ne_zero (X_condT e5 one_ne_zero hsetB)) hincB
      exact X_fin this ⟨rfl, hSB (fun h => by omega)⟩ (by simp [Expr.size, at_])
    · have h51 : st.regs 5 = 1 := by omega
      have e5 : (Expr.bin .eq (.reg 5) (.const 0)).eval w st = some 0 := by
        simp [Expr.eval, BinOp.eval, h50]
      by_cases hlt : st.rmem (L.KB + st.regs 4) < st.rmem (L.KB + x)
      · have eL : (Expr.rlt (.load (at_ 12 4)) (.load (at_ 12 3))).eval w st = some 1 := by
          simp [Expr.eval, RExpr.eval, BinOp.eval, at_, r12, hx, hKx, hKb, hw0, hlt]
        have : Triple w p ω (· = st) scanBody _ _ := X_seq (X_condT eT one_ne_zero (X_condF e5 (X_condT eL one_ne_zero hsetB))) hincB
        refine X_fin this ⟨rfl, hSB (fun _ => ?_)⟩ (by simp [Expr.size, RExpr.size, at_])
        rw [← rK, ← rK, hx]; exact hlt.le
      · have eL : (Expr.rlt (.load (at_ 12 4)) (.load (at_ 12 3))).eval w st = some 0 := by
          simp [Expr.eval, RExpr.eval, BinOp.eval, at_, r12, hx, hKx, hKb, hw0, hlt]
        have : Triple w p ω (· = st) scanBody _ _ := X_seq (X_condT eT one_ne_zero (X_condF e5 (X_condF eL X_nop))) hinc
        refine X_fin this ⟨rfl, ?_⟩ (by simp [Expr.size, RExpr.size, at_])
        refine sinv_step hI0 rfl rfl (fun r a b c => by simp [a])
          (by simp [hx]) (Or.inl ⟨by simp, by simp, Or.inr ⟨h51, ?_⟩⟩)
        rw [← rK, ← rK, hx]; exact not_lt.1 hlt
  · have eF : (Expr.bin .eq (.load (at_ 10 3)) (.const 0)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, at_, r10, hx, hVx, hv0]
    have : Triple w p ω (· = st) scanBody _ _ := X_seq (X_condF eF X_nop) hinc
    refine X_fin this ⟨rfl, ?_⟩ (by simp [Expr.size, at_])
    refine sinv_step hI0 rfl rfl (fun r a b c => by simp [a])
      (by simp [hx]) (Or.inl ⟨by simp, by simp, Or.inl ?_⟩)
    rw [hx, ← mV]; exact hv0

/-- **The scan loop** (cost `≤ 44n + 4`). -/
theorem scanLoop_triple {st0 : State} (h0 : st0.regs 0 = n) (h10 : st0.regs 10 = L.VB)
    (h12 : st0.regs 12 = L.KB) (hV : L.VB + n < 2 ^ w) (hK : L.KB + n < 2 ^ w) :
    Triple w p ω (SInv (n := n) L st0 n) scanLoop
      (fun o st => o = .normal ∧ SInv (n := n) L st0 0 st) (n * 44 + 4) := by
  have hw1 : 1 < 2 ^ w ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (by omega)
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := SInv (n := n) L st0)
    (e := .bin .lt (.reg 3) (.reg 0)) (b := 40)
    (fun k st hI => ⟨1, by
      obtain ⟨_, _, hreg, hc, _⟩ := hI
      have r0 : st.regs 0 = n := (hreg 0 (by omega) (by omega) (by omega)).trans h0
      have hlt : st.regs 3 < n := by omega
      have : 1 < 2 ^ w := by rcases hw1 with h | h <;> omega
      simp [Expr.eval, BinOp.eval, r0, hlt, this], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨_, _, hreg, hc, _⟩ := hI
      have r0 : st.regs 0 = n := (hreg 0 (by omega) (by omega) (by omega)).trans h0
      have : st.regs 3 = n := by omega
      simp [Expr.eval, BinOp.eval, r0, this])
    (scanBody_triple h10 h12 hV hK) n
  exact triple_cost_mono h (by simp only [Expr.size]; omega)

/-- The scan initialisation reaches the scan invariant. -/
theorem scanInit_triple {st0 : State} (hn : 0 < n) :
    Triple w p ω (· = st0) scanInit
      (fun o st => o = .normal ∧ SInv (n := n) L st0 n st) 8 := by
  have e0 : ∀ st : State, (Expr.const 0).eval w st = some 0 := fun st => by
    simp [Expr.eval]
  have := X_seq (X_assign (w := w) (p := p) (ω := ω) (r := 3) (e0 st0))
    (X_seq (X_assign (r := 5) (e0 _)) (X_assign (r := 4) (e0 _)))
  refine X_fin this ⟨rfl, ?_⟩ (by simp [Expr.size])
  refine ⟨rfl, rfl, fun r a b c => by simp [a, b, c], by simp, by simp [hn], by simp, ?_, ?_⟩
  · intro _ u hu; simp at hu
  · intro h; simp at h

end Scan

/-! ### The round invariant -/

/-- The visited set. -/
def vis (st : State) : Finset (Fin n) := univ.filter fun v => st.mem (L.VB + v) = 1

/-- The vertices visited before `x`. -/
def before (st : State) (x : Fin n) : Finset (Fin n) :=
  (vis L st).filter fun u => st.mem (L.OB + u) < st.mem (L.OB + x)

/-- **Round invariant** after `t` rounds. -/
def RInv (t : ℕ) (st : State) : Prop :=
  Regs (n := n) (m := m) L st ∧ st.regs 2 = t ∧ t ≤ n ∧ Data G st ∧
    (∀ v : Fin n, st.mem (L.VB + v) = 0 ∨ st.mem (L.VB + v) = 1) ∧
    (vis (n := n) L st).card = t ∧
    (∀ v ∈ vis (n := n) L st, st.mem (L.OB + v) < t) ∧
    (∀ u ∈ vis (n := n) L st, ∀ v ∈ vis (n := n) L st, st.mem (L.OB + u) = st.mem (L.OB + v) → u = v) ∧
    (∀ v, v ∉ vis (n := n) L st → st.rmem (L.KB + v) = keyS G (vis (n := n) L st) v) ∧
    (∀ v ∈ vis (n := n) L st, st.rmem (L.AB + v) = keyS G (before L st v) v) ∧
    (∀ v ∈ vis (n := n) L st, ∀ u, (u ∉ vis (n := n) L st ∨ st.mem (L.OB + v) ≤ st.mem (L.OB + u)) →
      keyS G (before L st v) u ≤ keyS G (before L st v) v) ∧
    (Simple G → ∀ (e : Fin m) (x y : Fin n), (G.ends e = (x, y) ∨ G.ends e = (y, x)) → x ≠ y →
      x ∈ vis (n := n) L st → (y ∉ vis (n := n) L st ∨ st.mem (L.OB + x) < st.mem (L.OB + y)) →
      st.rmem (L.LB + e) = keyS G (before L st x) y)

/-! ### The edge loop -/

/-- The state after `lo[j] := key[y]; key[y] := key[y] + c_j` (addresses `lj`, `ky`). -/
def fireRm (st : State) (lj ky : ℕ) (c : ℝ) : ℕ → ℝ :=
  Function.update (Function.update st.rmem lj (st.rmem ky)) ky
    (Function.update st.rmem lj (st.rmem ky) ky + c)

def fireSt (st : State) (lj ky : ℕ) (c : ℝ) : State :=
  { st with rmem := fireRm st lj ky c, touched := max (st.touch lj) (ky + 1) }

@[simp] lemma fireSt_mem (st : State) (lj ky : ℕ) (c : ℝ) : (fireSt st lj ky c).mem = st.mem := rfl
@[simp] lemma fireSt_regs (st : State) (lj ky : ℕ) (c : ℝ) :
    (fireSt st lj ky c).regs = st.regs := rfl

lemma fireSt_rmem (st : State) {lj ky : ℕ} (c : ℝ) (h : ky ≠ lj) :
    (fireSt st lj ky c).rmem =
      Function.update (Function.update st.rmem lj (st.rmem ky)) ky (st.rmem ky + c) := by
  simp [fireSt, fireRm, Function.update_of_ne h]

/-- Under `Simple`, no earlier edge joins the same two vertices. -/
lemma joinSum_simple (hs : Simple G) {b v : Fin n} {jf : Fin m} (hj : Joins G b v jf) :
    joinSum G b v jf = 0 := by
  unfold joinSum
  refine Finset.sum_eq_zero (fun f _ => ite_eq_right_iff.2 ?_)
  rintro ⟨hf, hlt⟩
  exfalso
  have : f = jf := by
    apply hs
    unfold Joins at hf hj
    rcases hf with hf | hf <;> rcases hj with hj | hj <;> rw [hf, hj] <;> simp
  subst this; omega

/-- Edge-loop invariant with `k` edges left, relative to the state `st3` at its start and the
newly visited vertex `b`. -/
def EInv (st3 : State) (b : Fin n) (k : ℕ) (st : State) : Prop :=
  st.mem = st3.mem ∧ (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → st.regs r = st3.regs r) ∧ st.regs 6 + k = m ∧
    (∀ a, (∀ v : Fin n, a ≠ L.KB + v) → (∀ f : Fin m, a ≠ L.LB + f) → st.rmem a = st3.rmem a) ∧
    (∀ v : Fin n, st3.mem (L.VB + v) = 0 →
      st.rmem (L.KB + v) = st3.rmem (L.KB + v) + joinSum G b v (st.regs 6)) ∧
    (∀ v : Fin n, st3.mem (L.VB + v) ≠ 0 → st.rmem (L.KB + v) = st3.rmem (L.KB + v)) ∧
    (∀ f : Fin m, (st.regs 6 ≤ f ∨ ∀ v : Fin n, st3.mem (L.VB + v) = 0 → ¬ Joins G b v f) →
      st.rmem (L.LB + f) = st3.rmem (L.LB + f)) ∧
    (Simple G → ∀ f : Fin m, (f : ℕ) < st.regs 6 → ∀ v : Fin n, st3.mem (L.VB + v) = 0 →
      Joins G b v f → st.rmem (L.LB + f) = st3.rmem (L.KB + v))

/-- An edge with no effect. -/
lemma einv_nop {st3 st st' : State} {b : Fin n} {k : ℕ} (hI : EInv G L st3 b (k + 1) st)
    (jf : Fin m) (hj : st.regs 6 = jf)
    (hno : ∀ v : Fin n, st3.mem (L.VB + v) = 0 → ¬ Joins G b v jf)
    (hm : st'.mem = st.mem) (hr : st'.rmem = st.rmem)
    (hreg : ∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → st'.regs r = st.regs r) (h6 : st'.regs 6 = jf + 1) :
    EInv G L st3 b k st' := by
  obtain ⟨im, ireg, icnt, ioth, ikey, ikv, ilo, ilo2⟩ := hI
  refine ⟨hm.trans im, fun r a b c => (hreg r a b c).trans (ireg r a b c), by omega,
    fun a h1 h2 => by rw [hr]; exact ioth a h1 h2, fun v hv => ?_, fun v hv => by
      rw [hr]; exact ikv v hv, fun f hf => ?_, fun hs f hf v hv hJ => ?_⟩
  · rw [hr, ikey v hv, h6, joinSum_succ G b v jf jf.2, hj]
    simp [hno v hv]
  · rw [hr]
    rcases hf with hf | hf
    · exact ilo f (Or.inl (by omega))
    · exact ilo f (Or.inr hf)
  · rw [hr]
    rw [h6] at hf
    rcases Nat.lt_succ_iff_lt_or_eq.1 hf with hf | hf
    · exact ilo2 hs f (by omega) v hv hJ
    · have : f = jf := Fin.ext hf
      subst this; exact absurd hJ (hno v hv)

/-- An edge that updates the unvisited end `v₀`. -/
lemma einv_fire {st3 st st' : State} {b : Fin n} {k : ℕ} (hI : EInv G L st3 b (k + 1) st)
    (hlay : L.KB + n ≤ L.LB) (jf : Fin m) (hj : st.regs 6 = jf) (v₀ : Fin n)
    (hv₀ : st3.mem (L.VB + v₀) = 0) (hJ₀ : Joins G b v₀ jf)
    (huniq : ∀ v : Fin n, st3.mem (L.VB + v) = 0 → Joins G b v jf → v = v₀)
    (hm : st'.mem = st.mem)
    (hr : st'.rmem = Function.update (Function.update st.rmem (L.LB + jf) (st.rmem (L.KB + v₀)))
      (L.KB + v₀) (st.rmem (L.KB + v₀) + G.cap jf))
    (hreg : ∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → st'.regs r = st.regs r) (h6 : st'.regs 6 = jf + 1) :
    EInv G L st3 b k st' := by
  obtain ⟨im, ireg, icnt, ioth, ikey, ikv, ilo, ilo2⟩ := hI
  have hKL : ∀ (v : Fin n) (f : Fin m), L.KB + (v : ℕ) ≠ L.LB + f := fun v f => by
    have := v.2; omega
  refine ⟨hm.trans im, fun r a b c => (hreg r a b c).trans (ireg r a b c), by omega,
    fun a h1 h2 => ?_, fun v hv => ?_, fun v hv => ?_, fun f hf => ?_, fun hs f hf v hv hJ => ?_⟩
  · rw [hr, Function.update_of_ne (h1 v₀), Function.update_of_ne (h2 jf)]
    exact ioth a h1 h2
  · rw [hr, h6, joinSum_succ G b v jf jf.2]
    by_cases hvv : v = v₀
    · subst hvv
      rw [Function.update_self, ikey v hv, hj]
      simp [hJ₀]; ring
    · have hne : L.KB + (v : ℕ) ≠ L.KB + v₀ := fun h => hvv (Fin.ext (by omega))
      rw [Function.update_of_ne hne, Function.update_of_ne (hKL v jf), ikey v hv, hj]
      have : ¬ Joins G b v jf := fun h => hvv (huniq v hv h)
      simp [this]
  · have hvv : v ≠ v₀ := fun h => hv (h ▸ hv₀)
    have hne : L.KB + (v : ℕ) ≠ L.KB + v₀ := fun h => hvv (Fin.ext (by omega))
    rw [hr, Function.update_of_ne hne, Function.update_of_ne (hKL v jf)]
    exact ikv v hv
  · have hfj : f ≠ jf := by
      rintro rfl
      rcases hf with hf | hf
      · omega
      · exact hf v₀ hv₀ hJ₀
    have hne : L.LB + (f : ℕ) ≠ L.LB + jf := fun h => hfj (Fin.ext (by omega))
    rw [hr, Function.update_of_ne (hKL v₀ f).symm, Function.update_of_ne hne]
    rcases hf with hf | hf
    · exact ilo f (Or.inl (by omega))
    · exact ilo f (Or.inr hf)
  · rw [h6] at hf
    rcases Nat.lt_succ_iff_lt_or_eq.1 hf with hf | hf
    · have hfj : f ≠ jf := fun h => by rw [h] at hf; omega
      have hne : L.LB + (f : ℕ) ≠ L.LB + jf := fun h => hfj (Fin.ext (by omega))
      rw [hr, Function.update_of_ne (hKL v₀ f).symm, Function.update_of_ne hne]
      exact ilo2 hs f (by omega) v hv hJ
    · have hfj : f = jf := Fin.ext hf
      subst hfj
      have hvv := huniq v hv hJ
      subst hvv
      rw [hr, Function.update_of_ne (hKL v f).symm, Function.update_self, ikey v hv, hj,
        joinSum_simple G hs hJ]
      ring

section Edge

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `updEnd` when the end in `xr` is `best` and the other end `y` is unvisited. -/
lemma updEnd_fire {st : State} {xr yr y j : ℕ} (hx : st.regs xr = st.regs 4)
    (hy : st.regs yr = y) (h6 : st.regs 6 = j) (h10 : st.regs 10 = L.VB)
    (h12 : st.regs 12 = L.KB) (h14 : st.regs 14 = L.LB) (hvy : st.mem (L.VB + y) = 0)
    (hVy : L.VB + y < 2 ^ w) (hKy : L.KB + y < 2 ^ w) (hLj : L.LB + j < 2 ^ w)
    (hw1 : 1 < 2 ^ w) (hKL : L.KB + y ≠ L.LB + j) (hjL : j ≠ L.LB + j) :
    Triple w p ω (· = st) (updEnd xr yr)
      (fun o s => o = .normal ∧ s = fireSt st (L.LB + j) (L.KB + y) (st.rmem j)) 32 := by
  have e1 : (Expr.bin .eq (.reg xr) (.reg 4)).eval w st = some 1 := by
    simp [Expr.eval, BinOp.eval, hx, hw1]
  have e2 : (Expr.bin .eq (.load (at_ 10 yr)) (.const 0)).eval w st = some 1 := by
    simp [Expr.eval, BinOp.eval, at_, h10, hy, hVy, hvy, hw1]
  have e3 : (at_ 14 6).eval w st = some (L.LB + j) := by
    simp [Expr.eval, BinOp.eval, at_, h14, h6, hLj]
  have e4 : (RExpr.load (at_ 12 yr)).eval w st = some (st.rmem (L.KB + y)) := by
    simp [RExpr.eval, Expr.eval, BinOp.eval, at_, h12, hy, hKy]
  let r' := Function.update st.rmem (L.LB + j) (st.rmem (L.KB + y))
  let st' : State := { st with rmem := r', touched := st.touch (L.LB + j) }
  have e5 : (at_ 12 yr).eval w st' = some (L.KB + y) := by
    simp [st', r', Expr.eval, BinOp.eval, at_, h12, hy, hKy]
  have e6 : (RExpr.add (.load (at_ 12 yr)) (.load (.reg 6))).eval w st' =
      some (st.rmem (L.KB + y) + st.rmem j) := by
    simp [st', r', RExpr.eval, Expr.eval, BinOp.eval, at_, h12, hy, hKy, h6,
      Function.update_of_ne hKL, Function.update_of_ne hjL]
  have h := X_condT (t := .nop) e1 one_ne_zero (X_condT (t := .nop) e2 one_ne_zero
    (X_seq (X_rstore (w := w) (p := p) (ω := ω) e3 e4) (X_rstore (st := st') e5 e6)))
  refine X_fin h ?_ (by simp [Expr.size, RExpr.size, at_])
  refine ⟨rfl, ?_⟩
  simp only [st', r', fireSt, fireRm, State.touch]
  rw [Function.update_of_ne hKL]

/-- `updEnd` when the end in `xr` is not `best`. -/
lemma updEnd_skip1 {st : State} {xr yr : ℕ} (hx : st.regs xr ≠ st.regs 4) :
    Triple w p ω (· = st) (updEnd xr yr) (fun o s => o = .normal ∧ s = st) 32 := by
  have e1 : (Expr.bin .eq (.reg xr) (.reg 4)).eval w st = some 0 := by
    simp [Expr.eval, BinOp.eval, hx]
  exact triple_cost_mono (X_condF e1 X_nop) (by simp [Expr.size])

/-- `updEnd` when the end in `xr` is `best` but the other end is visited. -/
lemma updEnd_skip2 {st : State} {xr yr y : ℕ} (hx : st.regs xr = st.regs 4)
    (hy : st.regs yr = y) (h10 : st.regs 10 = L.VB) (hvy : st.mem (L.VB + y) ≠ 0)
    (hVy : L.VB + y < 2 ^ w) (hw1 : 1 < 2 ^ w) :
    Triple w p ω (· = st) (updEnd xr yr) (fun o s => o = .normal ∧ s = st) 32 := by
  have e1 : (Expr.bin .eq (.reg xr) (.reg 4)).eval w st = some 1 := by
    simp [Expr.eval, BinOp.eval, hx, hw1]
  have e2 : (Expr.bin .eq (.load (at_ 10 yr)) (.const 0)).eval w st = some 0 := by
    simp [Expr.eval, BinOp.eval, at_, h10, hy, hVy, hvy]
  exact triple_cost_mono (X_condT e1 one_ne_zero (X_condF e2 X_nop))
    (by simp [Expr.size, at_])

/-- Facts about the state `st3` at the start of the edge loop. -/
def EHyp (st3 : State) (b : Fin n) : Prop :=
  st3.regs 1 = m ∧ st3.regs 4 = b ∧ st3.regs 10 = L.VB ∧ st3.regs 12 = L.KB ∧
    st3.regs 14 = L.LB ∧ EdgesIn G st3.mem ∧ (∀ j : Fin m, st3.rmem j = G.cap j) ∧
    st3.mem (L.VB + b) = 1

/-- **One edge** (cost `≤ 90`). -/
theorem edgeBody_triple {st3 : State} {b : Fin n} (hok : L.ok n m w) (hH : EHyp G L st3 b)
    (k : ℕ) :
    Triple w p ω (EInv G L st3 b (k + 1)) edgeBody
      (fun o st => o = .normal ∧ EInv G L st3 b k st) 90 := by
  obtain ⟨hV2, hVO, hO, hmK, hKA, hAL, hL, hn0⟩ := hok
  obtain ⟨h1, h4, h10, h12, h14, hE, hcap, hb⟩ := hH
  refine X_of fun st hI => ?_
  have hI0 := hI
  obtain ⟨im, ireg, icnt, ioth, ikey, ikv, ilo, ilo2⟩ := hI
  obtain ⟨j, hj6⟩ : ∃ j, st.regs 6 = j := ⟨_, rfl⟩
  have hjm : j < m := by omega
  let jf : Fin m := ⟨j, hjm⟩
  have hj : st.regs 6 = jf := hj6
  have hw1 : 1 < 2 ^ w := by omega
  have r4 : st.regs 4 = b := (ireg 4 (by omega) (by omega) (by omega)).trans h4
  have r10 : st.regs 10 = L.VB := (ireg 10 (by omega) (by omega) (by omega)).trans h10
  have r12 : st.regs 12 = L.KB := (ireg 12 (by omega) (by omega) (by omega)).trans h12
  have r14 : st.regs 14 = L.LB := (ireg 14 (by omega) (by omega) (by omega)).trans h14
  rcases hxy : G.ends jf with ⟨x, y⟩
  have hEj := hE jf
  rw [hxy] at hEj
  have hjj : j + j < 2 ^ w := by omega
  have hjj1 : j + j + 1 < 2 ^ w := by omega
  have hj1 : j + 1 < 2 ^ w := by omega
  have ex : (Expr.load (.bin .add (.reg 6) (.reg 6))).eval w st = some (x : ℕ) := by
    have : st.mem (j + j) = x := by rw [im, ← two_mul]; exact hEj.1
    simp [Expr.eval, BinOp.eval, hj6, hjj, this]
  let sta : State := { st with regs := Function.update st.regs 7 x }
  have ey : (Expr.load (.bin .add (.bin .add (.reg 6) (.reg 6)) (.const 1))).eval w sta =
      some (y : ℕ) := by
    have : st.mem (j + j + 1) = y := by rw [im, ← two_mul]; exact hEj.2
    simp [sta, Expr.eval, BinOp.eval, hj6, hjj, hjj1, hw1, this]
  let stb : State := { sta with regs := Function.update sta.regs 8 y }
  have hA : Triple w p ω (· = st) (.assign 7 (.load (.bin .add (.reg 6) (.reg 6))))
      (fun o s => o = .normal ∧ s = sta) 5 := by
    simpa [Expr.size] using X_assign (w := w) (p := p) (ω := ω) (r := 7) ex
  have hB : Triple w p ω (· = sta)
      (.assign 8 (.load (.bin .add (.bin .add (.reg 6) (.reg 6)) (.const 1))))
      (fun o s => o = .normal ∧ s = stb) 7 := by
    simpa [Expr.size] using X_assign (w := w) (p := p) (ω := ω) (r := 8) ey
  have b7 : stb.regs 7 = x := by simp [stb, sta]
  have b8 : stb.regs 8 = y := by simp [stb]
  have b4 : stb.regs 4 = b := by simp [stb, sta, r4]
  have b6 : stb.regs 6 = j := by simp [stb, sta, hj6]
  have b10 : stb.regs 10 = L.VB := by simp [stb, sta, r10]
  have b12 : stb.regs 12 = L.KB := by simp [stb, sta, r12]
  have b14 : stb.regs 14 = L.LB := by simp [stb, sta, r14]
  have bm : stb.mem = st3.mem := by simp [stb, sta, im]
  have hcj : st.rmem j = G.cap jf := by
    rw [ioth j (fun v => by omega) (fun f => by omega)]; exact hcap jf
  have hxn := x.2
  have hyn := y.2
  -- the increment on any state with register 6 = j
  have hinc : ∀ s : State, s.regs 6 = j → Triple w p ω (· = s) (incr 6)
      (fun o s' => o = .normal ∧ s' = { s with regs := Function.update s.regs 6 (j + 1) }) 4 := by
    intro s hs
    have e : (Expr.bin .add (.reg 6) (.const 1)).eval w s = some (j + 1) := by
      simp [Expr.eval, BinOp.eval, hs, hj1, hw1]
    simpa [incr, Expr.size] using X_assign (w := w) (p := p) (ω := ω) (r := 6) e
  have hregs : ∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 →
      (Function.update stb.regs 6 (j + 1)) r = st.regs r := by
    intro r a b c; simp [stb, sta, a, b, c]
  -- the joins characterisation
  have hJ : ∀ v : Fin n, Joins G b v jf ↔ (x = b ∧ y = v) ∨ (x = v ∧ y = b) := by
    intro v; simp [Joins, hxy]
  have hbv : ∀ v : Fin n, st3.mem (L.VB + v) = 0 → v ≠ b := fun v hv h => by
    rw [h, hb] at hv; exact one_ne_zero hv
  by_cases hxb : x = b
  · by_cases hy0 : st3.mem (L.VB + y) = 0
    · -- case A: update `y`
      have hyb : y ≠ b := hbv y hy0
      have hF := updEnd_fire (L := L) (w := w) (p := p) (ω := ω) (st := stb) (xr := 7) (yr := 8)
        (j := j) (by rw [b7, b4, hxb]) b8 b6 b10 b12 b14 (by rw [bm]; exact hy0) (by omega)
        (by omega) (by omega) hw1 (by omega) (by omega)
      let stF := fireSt stb (L.LB + j) (L.KB + y) (stb.rmem j)
      have hS := updEnd_skip1 (w := w) (p := p) (ω := ω) (st := stF) (xr := 8) (yr := 7)
        (by simp [stF, b8, b4]; exact fun h => hyb (Fin.ext h))
      have hI' := hinc stF (by simp [stF, b6])
      have hall : Triple w p ω (· = st) edgeBody _ _ := X_seq hA (X_seq hB (X_seq hF (X_seq hS hI')))
      refine X_fin hall ⟨rfl, ?_⟩ (by norm_num)
      refine einv_fire G L hI0 (by omega) jf hj y hy0 ((hJ y).2 (Or.inl ⟨hxb, rfl⟩)) (fun v hv hv' => ?_)
        (by simp [stF, bm, im]) ?_ (fun r h6' h7' h8' => by simpa [stF] using hregs r h6' h7' h8') (by simp [jf])
      · rcases (hJ v).1 hv' with ⟨_, h⟩ | ⟨h, _⟩
        · exact h.symm
        · exact absurd (h ▸ hxb) (hbv v hv)
      · have hne : L.KB + (y : ℕ) ≠ L.LB + j := by omega
        simp only [stF]
        rw [fireSt_rmem _ _ hne]
        simp [stb, sta, hcj]; rfl
    · -- case B: nothing
      have hS1 := updEnd_skip2 (w := w) (p := p) (ω := ω) (L := L) (st := stb) (xr := 7) (yr := 8)
        (by rw [b7, b4, hxb]) b8 b10 (by rw [bm]; exact hy0) (by omega) hw1
      have hS2 : Triple w p ω (· = stb) (updEnd 8 7) (fun o s => o = .normal ∧ s = stb) 32 := by
        by_cases hyb : y = b
        · exact updEnd_skip2 (L := L) (y := x) (by rw [b8, b4, hyb]) b7 b10
            (by rw [bm, hxb, hb]; exact one_ne_zero) (by omega) hw1
        · exact updEnd_skip1 (by rw [b8, b4]; exact fun h => hyb (Fin.ext h))
      have hall : Triple w p ω (· = st) edgeBody _ _ :=
        X_seq hA (X_seq hB (X_seq hS1 (X_seq hS2 (hinc stb b6))))
      refine X_fin hall ⟨rfl, ?_⟩ (by norm_num)
      refine einv_nop G L hI0 jf hj (fun v hv hv' => ?_) (by simp [stb, sta])
        (by simp [stb, sta]) (fun r h6' h7' h8' => hregs r h6' h7' h8') (by simp [jf])
      rcases (hJ v).1 hv' with ⟨_, h⟩ | ⟨h, _⟩
      · exact hy0 (h ▸ hv)
      · exact hbv v hv (h ▸ hxb)
  · have hS1 := updEnd_skip1 (w := w) (p := p) (ω := ω) (st := stb) (xr := 7) (yr := 8)
      (by rw [b7, b4]; exact fun h => hxb (Fin.ext h))
    by_cases hyb : y = b
    · by_cases hx0 : st3.mem (L.VB + x) = 0
      · -- case C1: update `x`
        have hF := updEnd_fire (L := L) (w := w) (p := p) (ω := ω) (st := stb) (xr := 8)
          (yr := 7) (j := j) (by rw [b8, b4, hyb]) b7 b6 b10 b12 b14 (by rw [bm]; exact hx0)
          (by omega) (by omega) (by omega) hw1 (by omega) (by omega)
        let stF := fireSt stb (L.LB + j) (L.KB + x) (stb.rmem j)
        have hI' := hinc stF (by simp [stF, b6])
        have hall : Triple w p ω (· = st) edgeBody _ _ :=
          X_seq hA (X_seq hB (X_seq hS1 (X_seq hF hI')))
        refine X_fin hall ⟨rfl, ?_⟩ (by norm_num)
        refine einv_fire G L hI0 (by omega) jf hj x hx0 ((hJ x).2 (Or.inr ⟨rfl, hyb⟩)) (fun v hv hv' => ?_)
          (by simp [stF, bm, im]) ?_ (fun r h6' h7' h8' => by simpa [stF] using hregs r h6' h7' h8') (by simp [jf])
        · rcases (hJ v).1 hv' with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h hxb
          · exact h.symm
        · have hne : L.KB + (x : ℕ) ≠ L.LB + j := by omega
          simp only [stF]
          rw [fireSt_rmem _ _ hne]
          simp [stb, sta, hcj]; rfl
      · -- case C2: nothing
        have hS2 := updEnd_skip2 (w := w) (p := p) (ω := ω) (L := L) (st := stb) (xr := 8)
          (yr := 7) (by rw [b8, b4, hyb]) b7 b10 (by rw [bm]; exact hx0) (by omega) hw1
        have hall : Triple w p ω (· = st) edgeBody _ _ :=
          X_seq hA (X_seq hB (X_seq hS1 (X_seq hS2 (hinc stb b6))))
        refine X_fin hall ⟨rfl, ?_⟩ (by norm_num)
        refine einv_nop G L hI0 jf hj (fun v hv hv' => ?_) (by simp [stb, sta])
          (by simp [stb, sta]) (fun r h6' h7' h8' => hregs r h6' h7' h8') (by simp [jf])
        rcases (hJ v).1 hv' with ⟨h, _⟩ | ⟨h, _⟩
        · exact hxb h
        · exact hx0 (h ▸ hv)
    · -- case C3: nothing
      have hS2 := updEnd_skip1 (w := w) (p := p) (ω := ω) (st := stb) (xr := 8) (yr := 7)
        (by rw [b8, b4]; exact fun h => hyb (Fin.ext h))
      have hall : Triple w p ω (· = st) edgeBody _ _ :=
        X_seq hA (X_seq hB (X_seq hS1 (X_seq hS2 (hinc stb b6))))
      refine X_fin hall ⟨rfl, ?_⟩ (by norm_num)
      refine einv_nop G L hI0 jf hj (fun v hv hv' => ?_) (by simp [stb, sta])
        (by simp [stb, sta]) (fun r h6' h7' h8' => hregs r h6' h7' h8') (by simp [jf])
      rcases (hJ v).1 hv' with ⟨h, _⟩ | ⟨_, h⟩
      · exact hxb h
      · exact hyb h

/-- **The edge loop** (cost `≤ 94m + 4`). -/
theorem edgeLoop_triple {st3 : State} {b : Fin n} (hok : L.ok n m w) (hH : EHyp G L st3 b) :
    Triple w p ω (EInv G L st3 b m) edgeLoop
      (fun o st => o = .normal ∧ EInv G L st3 b 0 st) (m * 94 + 4) := by
  have hw1 : 1 < 2 ^ w := by obtain ⟨_, _, _, _, _, _, _, hn⟩ := hok; omega
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := EInv G L st3 b)
    (e := .bin .lt (.reg 6) (.reg 1)) (b := 90)
    (fun k st hI => ⟨1, by
      obtain ⟨_, hreg, hc, _⟩ := hI
      have r1 : st.regs 1 = m := (hreg 1 (by omega) (by omega) (by omega)).trans hH.1
      have hlt : st.regs 6 < m := by omega
      simp [Expr.eval, BinOp.eval, r1, hlt, hw1], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨_, hreg, hc, _⟩ := hI
      have r1 : st.regs 1 = m := (hreg 1 (by omega) (by omega) (by omega)).trans hH.1
      have : st.regs 6 = m := by omega
      simp [Expr.eval, BinOp.eval, r1, this])
    (edgeBody_triple G L hok hH) m
  exact triple_cost_mono h (by simp only [Expr.size]; omega)

/-- The edge invariant holds at the start (register `6 = 0`). -/
lemma einv_init {st3 : State} {b : Fin n} (h6 : st3.regs 6 = 0) : EInv G L st3 b m st3 := by
  refine ⟨rfl, fun _ _ _ _ => rfl, by omega, fun _ _ _ => rfl, fun v _ => ?_, fun _ _ => rfl,
    fun _ _ => rfl, fun _ f hf => by omega⟩
  rw [h6, joinSum_zero]; ring

end Edge

/-! ### One round preserves the round invariant -/

lemma mem_vis {st : State} {v : Fin n} : v ∈ vis L st ↔ st.mem (L.VB + v) = 1 := by
  simp [vis]

/-- **The round step, as a statement about the final state.** -/
lemma rinv_next {w t : ℕ} {st0 s6 : State} (hI : RInv G L t st0) (hok : L.ok n m w)
    (ht : t < n) (b : Fin n) (hb0 : st0.mem (L.VB + b) = 0)
    (hmax : ∀ u : Fin n, st0.mem (L.VB + u) = 0 → st0.rmem (L.KB + u) ≤ st0.rmem (L.KB + b))
    (hmem : s6.mem = Function.update (Function.update st0.mem (L.VB + b) 1) (L.OB + b) t)
    (hreg : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 →
      s6.regs r = st0.regs r)
    (h2 : s6.regs 2 = t + 1)
    (ha : ∀ a, (∀ v : Fin n, a ≠ L.KB + v) → (∀ f : Fin m, a ≠ L.LB + f) → a ≠ L.AB + b →
      s6.rmem a = st0.rmem a)
    (hab : s6.rmem (L.AB + b) = st0.rmem (L.KB + b))
    (hkey : ∀ v : Fin n, st0.mem (L.VB + v) = 0 → v ≠ b →
      s6.rmem (L.KB + v) = st0.rmem (L.KB + v) + joinSum G b v m)
    (hlo : ∀ f : Fin m, (∀ v : Fin n, st0.mem (L.VB + v) = 0 → v ≠ b → ¬ Joins G b v f) →
      s6.rmem (L.LB + f) = st0.rmem (L.LB + f))
    (hlo2 : Simple G → ∀ (f : Fin m) (v : Fin n), st0.mem (L.VB + v) = 0 → v ≠ b →
      Joins G b v f → s6.rmem (L.LB + f) = st0.rmem (L.KB + v)) :
    RInv G L (t + 1) s6 := by
  obtain ⟨⟨r0, r1, r10, r11, r12, r13, r14⟩, h2', htn, ⟨hE, hcap⟩, h01, hcard, hord, hinj,
    hkeyI, hatt, hMA, hloI⟩ := hI
  obtain ⟨hV2, hVO, hO, hmK, hKA, hAL, hL, hn0⟩ := hok
  have hbn := b.2
  have mV : ∀ v : Fin n, s6.mem (L.VB + v) = if v = b then 1 else st0.mem (L.VB + v) := by
    intro v
    have h1 : L.VB + (v : ℕ) ≠ L.OB + b := by have := v.2; omega
    rw [hmem, Function.update_of_ne h1]
    by_cases hv : v = b
    · subst hv; simp
    · have : L.VB + (v : ℕ) ≠ L.VB + b := fun h => hv (Fin.ext (by omega))
      simp [hv, Function.update_of_ne this]
  have mO : ∀ v : Fin n, s6.mem (L.OB + v) = if v = b then t else st0.mem (L.OB + v) := by
    intro v
    by_cases hv : v = b
    · subst hv; simp [hmem]
    · have h1 : L.OB + (v : ℕ) ≠ L.OB + b := fun h => hv (Fin.ext (by omega))
      have h2 : L.OB + (v : ℕ) ≠ L.VB + b := by have := v.2; omega
      simp [hmem, hv, Function.update_of_ne h1, Function.update_of_ne h2]
  have hbvis : b ∉ vis L st0 := by rw [mem_vis, hb0]; exact zero_ne_one
  have hvis : vis L s6 = insert b (vis L st0) := by
    ext v
    simp only [mem_insert, mem_vis, mV]
    by_cases hv : v = b <;> simp [hv]
  have unv : ∀ v : Fin n, v ∉ vis (n := n) L st0 → st0.mem (L.VB + v) = 0 := by
    intro v hv; rw [mem_vis] at hv; rcases h01 v with h | h
    · exact h
    · exact absurd h hv
  have hbefb : before L s6 b = vis L st0 := by
    ext u
    simp only [before, hvis, mem_filter, mem_insert, mO]
    by_cases hu : u = b
    · subst hu; simp [hbvis]
    · simp only [hu, ite_true, ite_false, false_or]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, hord u h⟩
  have hbef : ∀ x ∈ vis (n := n) L st0, before L s6 x = before L st0 x := by
    intro x hx
    have hxb : x ≠ b := fun h => hbvis (h ▸ hx)
    have hxt := hord x hx
    ext u
    simp only [before, hvis, mem_filter, mem_insert, mO, hxb, ite_false]
    by_cases hu : u = b
    · subst hu; simp [hbvis]; omega
    · simp [hu]
  refine ⟨⟨(hreg 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans r0, (hreg 1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans r1, (hreg 10 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).trans r10, (hreg 11 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).trans r11, (hreg 12 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)).trans r12, (hreg 13 (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans r13,
      (hreg 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans r14⟩, h2, by omega, ⟨fun j => ?_, fun j => ?_⟩, fun v => ?_, ?_,
      fun v hv => ?_, fun u hu v hv huv => ?_, fun v hv => ?_, fun v hv => ?_,
      fun v hv u hu => ?_, fun hs e x y hxy hne hx hy => ?_⟩
  · -- edges
    have h1 : 2 * (j : ℕ) ≠ L.OB + b := by have := j.2; omega
    have h2 : 2 * (j : ℕ) ≠ L.VB + b := by have := j.2; omega
    have h3 : 2 * (j : ℕ) + 1 ≠ L.OB + b := by have := j.2; omega
    have h4 : 2 * (j : ℕ) + 1 ≠ L.VB + b := by have := j.2; omega
    rw [hmem, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4]
    exact hE j
  · rw [ha j (fun v => by have := j.2; omega) (fun f => by have := j.2; omega)
      (by have := j.2; omega)]
    exact hcap j
  · rw [mV]; split_ifs
    · exact Or.inr rfl
    · exact h01 v
  · rw [hvis, card_insert_of_notMem hbvis, hcard]
  · rw [hvis, mem_insert] at hv
    rw [mO]
    rcases hv with rfl | hv
    · simp
    · have : v ≠ b := fun h => hbvis (h ▸ hv)
      simp [this]; have := hord v hv; omega
  · rw [hvis, mem_insert] at hu hv
    rw [mO, mO] at huv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · rfl
    · have : v ≠ u := fun h => hbvis (h ▸ hv)
      simp [this] at huv; have := hord v hv; omega
    · have : u ≠ v := fun h => hbvis (h ▸ hu)
      simp [this] at huv; have := hord u hu; omega
    · have hub : u ≠ b := fun h => hbvis (h ▸ hu)
      have hvb : v ≠ b := fun h => hbvis (h ▸ hv)
      simp [hub, hvb] at huv
      exact hinj u hu v hv huv
  · -- keys
    rw [hvis, mem_insert, not_or] at hv
    obtain ⟨hvb, hv⟩ := hv
    rw [hkey v (unv v hv) hvb, hkeyI v hv, joinSum_full, hvis,
      keyS_insert G hbvis hv hvb]
  · -- attachments
    rw [hvis, mem_insert] at hv
    rcases hv with rfl | hv
    · rw [hab, hbefb, hkeyI v hbvis]
    · have hvb : v ≠ b := fun h => hbvis (h ▸ hv)
      rw [ha _ (fun u => by have := u.2; omega) (fun f => by have := f.2; omega)
        (fun h => hvb (Fin.ext (by omega))), hatt v hv, hbef v hv]
  · -- the MA property
    rw [hvis, mem_insert] at hv
    rcases hv with rfl | hv
    · rw [hbefb]
      by_cases huv : u ∈ vis L s6
      · rcases hu with hu | hu
        · exact absurd huv hu
        · rw [mO, mO] at hu
          by_cases hub : u = v
          · rw [hub]
          · rw [hvis, mem_insert] at huv
            rcases huv with huv | huv
            · exact absurd huv hub
            · simp [hub] at hu; have := hord u huv; omega
      · rw [hvis, mem_insert, not_or] at huv
        rw [← hkeyI u huv.2, ← hkeyI v hbvis]
        exact hmax u (unv u huv.2)
    · have hvb : v ≠ b := fun h => hbvis (h ▸ hv)
      rw [hbef v hv]
      refine hMA v hv u ?_
      rcases hu with hu | hu
      · rw [hvis, mem_insert, not_or] at hu; exact Or.inl hu.2
      · rw [mO, mO] at hu
        by_cases hub : u = b
        · exact Or.inl (hub ▸ hbvis)
        · simp [hub, hvb] at hu; exact Or.inr hu
  · -- the recorded `ℓ_e`
    rw [hvis, mem_insert] at hx
    rcases hx with rfl | hx
    · have hy' : y ∉ vis L s6 := by
        intro hyv
        rcases hy with hy | hy
        · exact hy hyv
        · rw [mO, mO] at hy
          have hyb : y ≠ x := fun h => hne h.symm
          rw [hvis, mem_insert] at hyv
          rcases hyv with hyv | hyv
          · exact hyb hyv
          · simp [hyb] at hy; have := hord y hyv; omega
      rw [hvis, mem_insert, not_or] at hy'
      rw [hbefb, hlo2 hs e y (unv y hy'.2) hy'.1 (by
        rcases hxy with h | h <;> [exact Or.inl h; exact Or.inr h]), hkeyI y hy'.2]
    · have hxb : x ≠ b := fun h => hbvis (h ▸ hx)
      have hold : y ∉ vis L st0 ∨ st0.mem (L.OB + x) < st0.mem (L.OB + y) := by
        rcases hy with hy | hy
        · rw [hvis, mem_insert, not_or] at hy; exact Or.inl hy.2
        · rw [mO, mO] at hy
          by_cases hyb : y = b
          · exact Or.inl (hyb ▸ hbvis)
          · simp [hyb, hxb] at hy; exact Or.inr hy
      rw [hbef x hx, hlo e (fun v hv hvb hJ => ?_), hloI hs e x y hxy hne hx hold]
      have hx1 : st0.mem (L.VB + x) = 1 := (mem_vis L).1 hx
      unfold Joins at hJ
      rcases hxy with h | h <;> rcases hJ with hJ | hJ <;> rw [h] at hJ <;>
        simp only [Prod.mk.injEq] at hJ
      · exact hxb hJ.1
      · rw [hJ.1, hv] at hx1; exact zero_ne_one hx1
      · rw [hJ.2, hv] at hx1; exact zero_ne_one hx1
      · exact hxb hJ.2

/-! ### One round on the machine -/

section Round

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The rest of a round after the scan, from a finished scan. -/
theorem roundRest_triple {t : ℕ} {st0 : State} (hok : L.ok n m w) (hI : RInv G L t st0)
    (ht : t < n) :
    Triple w p ω (SInv (n := n) L st0 0)
      (.seq mark (.seq (.assign 6 (.const 0)) (.seq edgeLoop (incr 2))))
      (fun o st => o = .normal ∧ RInv G L (t + 1) st) (m * 94 + 34) := by
  have hok0 := hok
  obtain ⟨hV2, hVO, hO, hmK, hKA, hAL, hL, hn0⟩ := hok
  have hI0 := hI
  obtain ⟨⟨r0, r1, r10, r11, r12, r13, r14⟩, r2, htn, ⟨hE, hcap⟩, h01, hcard, hord, hinj,
    hkeyI, hatt, hMA, hloI⟩ := hI
  have hw1 : 1 < 2 ^ w := by omega
  refine X_of fun s2 hS => ?_
  obtain ⟨sm, srm, sreg, s3, s4, s5, sno, syes⟩ := hS
  -- some vertex is unvisited, so a candidate was found
  obtain ⟨u0, hu0⟩ : ∃ u : Fin n, u ∉ vis (n := n) L st0 := by
    by_contra h
    push Not at h
    have : vis (n := n) L st0 = univ := eq_univ_of_forall h
    rw [this, card_univ, Fintype.card_fin] at hcard
    omega
  have hu00 : st0.mem (L.VB + u0) = 0 := by
    rcases h01 u0 with h | h
    · exact h
    · exact absurd ((mem_vis L).2 h) hu0
  have h51 : s2.regs 5 = 1 := by
    rcases s5 with h | h
    · exact absurd hu00 (sno h u0 (by omega))
    · exact h
  obtain ⟨hb0', hmax'⟩ := syes h51
  let b : Fin n := ⟨s2.regs 4, s4⟩
  have hb4 : s2.regs 4 = b := rfl
  have hb0 : st0.mem (L.VB + b) = 0 := hb0'
  have hmax : ∀ u : Fin n, st0.mem (L.VB + u) = 0 → st0.rmem (L.KB + u) ≤ st0.rmem (L.KB + b) :=
    fun u hu => hmax' u (by omega) hu
  have hbn := b.2
  have q : ∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → s2.regs r = st0.regs r := sreg
  -- the mark step
  have e1 : (at_ 10 4).eval w s2 = some (L.VB + b) := by
    simp [Expr.eval, BinOp.eval, at_, q 10 (by omega) (by omega) (by omega), r10, hb4,
      show L.VB + (b : ℕ) < 2 ^ w by omega]
  have e1' : (Expr.const 1).eval w s2 = some 1 := by simp [Expr.eval, hw1]
  let sA : State := { s2 with mem := Function.update s2.mem (L.VB + b) 1,
                              touched := s2.touch (L.VB + b) }
  have e2 : (at_ 11 4).eval w sA = some (L.OB + b) := by
    simp [sA, Expr.eval, BinOp.eval, at_, q 11 (by omega) (by omega) (by omega), r11, hb4,
      show L.OB + (b : ℕ) < 2 ^ w by omega]
  have e2' : (Expr.reg 2).eval w sA = some t := by
    simp [sA, Expr.eval, q 2 (by omega) (by omega) (by omega), r2]
  let sB : State := { sA with mem := Function.update sA.mem (L.OB + b) t,
                              touched := sA.touch (L.OB + b) }
  have e3 : (at_ 13 4).eval w sB = some (L.AB + b) := by
    simp [sB, sA, Expr.eval, BinOp.eval, at_, q 13 (by omega) (by omega) (by omega), r13, hb4,
      show L.AB + (b : ℕ) < 2 ^ w by omega]
  have e3' : (RExpr.load (at_ 12 4)).eval w sB = some (st0.rmem (L.KB + b)) := by
    simp [sB, sA, RExpr.eval, Expr.eval, BinOp.eval, at_, q 12 (by omega) (by omega) (by omega),
      r12, hb4, show L.KB + (b : ℕ) < 2 ^ w by omega, srm]
  let sC : State := { sB with rmem := Function.update sB.rmem (L.AB + b) (st0.rmem (L.KB + b)),
                              touched := sB.touch (L.AB + b) }
  have hmark : Triple w p ω (· = s2) mark (fun o s => o = .normal ∧ s = sC) 20 :=
    triple_cost_mono (X_seq (X_store (w := w) (p := p) (ω := ω) e1 e1')
      (X_seq (X_store e2 e2') (X_rstore e3 e3'))) (by simp [Expr.size, RExpr.size, at_])
  let st3 : State := { sC with regs := Function.update sC.regs 6 0 }
  have h6 : Triple w p ω (· = sC) (.assign 6 (.const 0)) (fun o s => o = .normal ∧ s = st3) 2 := by
    simpa [Expr.size] using X_assign (w := w) (p := p) (ω := ω) (st := sC) (r := 6)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  -- facts about `st3`
  have m3 : st3.mem = Function.update (Function.update st0.mem (L.VB + b) 1) (L.OB + b) t := by
    simp [st3, sC, sB, sA, sm]
  have rm3 : st3.rmem = Function.update st0.rmem (L.AB + b) (st0.rmem (L.KB + b)) := by
    simp [st3, sC, sB, sA, srm]
  have reg3 : ∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → st3.regs r = st0.regs r := by
    intro r a b c d; simp [st3, sC, sB, sA, d, q r a b c]
  have v3 : ∀ v : Fin n, st3.mem (L.VB + v) = 0 ↔ st0.mem (L.VB + v) = 0 ∧ v ≠ b := by
    intro v
    have h1 : L.VB + (v : ℕ) ≠ L.OB + b := by have := v.2; omega
    rw [m3, Function.update_of_ne h1]
    by_cases hv : v = b
    · subst hv; simp
    · have : L.VB + (v : ℕ) ≠ L.VB + b := fun h => hv (Fin.ext (by omega))
      simp [hv, Function.update_of_ne this]
  have hH : EHyp G L st3 b := by
    refine ⟨(reg3 1 (by omega) (by omega) (by omega) (by omega)).trans r1, by simp [st3, sC, sB,
      sA, hb4], (reg3 10 (by omega) (by omega) (by omega) (by omega)).trans r10,
      (reg3 12 (by omega) (by omega) (by omega) (by omega)).trans r12,
      (reg3 14 (by omega) (by omega) (by omega) (by omega)).trans r14, fun j => ?_, fun j => ?_,
      ?_⟩
    · have h1 : 2 * (j : ℕ) ≠ L.OB + b := by have := j.2; omega
      have h2 : 2 * (j : ℕ) ≠ L.VB + b := by have := j.2; omega
      have h3 : 2 * (j : ℕ) + 1 ≠ L.OB + b := by have := j.2; omega
      have h4 : 2 * (j : ℕ) + 1 ≠ L.VB + b := by have := j.2; omega
      rw [m3, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
        Function.update_of_ne h4]
      exact hE j
    · rw [rm3, Function.update_of_ne (by have := j.2; omega)]; exact hcap j
    · have h1 : L.VB + (b : ℕ) ≠ L.OB + b := by omega
      rw [m3, Function.update_of_ne h1]; simp
  have hedge := edgeLoop_triple (w := w) (p := p) (ω := ω) G L hok0 hH
  -- the final increment and the invariant
  have hfin : Triple w p ω (EInv G L st3 b 0) (incr 2)
      (fun o st => o = .normal ∧ RInv G L (t + 1) st) 4 := by
    refine X_of fun s5 hE5 => ?_
    obtain ⟨m5, reg5, cnt5, oth5, key5, kv5, lo5, lo25⟩ := hE5
    have r52 : s5.regs 2 = t := by
      rw [reg5 2 (by omega) (by omega) (by omega), reg3 2 (by omega) (by omega) (by omega)
        (by omega), r2]
    have e : (Expr.bin .add (.reg 2) (.const 1)).eval w s5 = some (t + 1) := by
      simp [Expr.eval, BinOp.eval, r52, hw1, show t + 1 < 2 ^ w by omega]
    have hx := X_assign (w := w) (p := p) (ω := ω) (r := 2) e
    refine X_fin hx ⟨rfl, ?_⟩ (by simp [Expr.size])
    have hKB : ∀ (v : Fin n), L.KB + (v : ℕ) ≠ L.AB + b := fun v => by have := v.2; omega
    have hLB : ∀ (f : Fin m), L.LB + (f : ℕ) ≠ L.AB + b := fun f => by have := f.2; omega
    refine rinv_next G L hI0 hok0 ht b hb0 hmax (by simp [m5, m3]) (fun r a b c d e f g => ?_)
      (by simp) (fun a h1 h2 h3 => ?_) ?_ (fun v hv hvb => ?_) (fun f hf => ?_)
      (fun hs f v hv hvb hJ => ?_)
    · simp only [Function.update_of_ne a]
      rw [reg5 r e f g, reg3 r b c d e]
    · simp only
      rw [oth5 a h1 h2, rm3, Function.update_of_ne h3]
    · simp only
      rw [oth5 _ (fun v => by have := v.2; omega) (fun f => by have := f.2; omega), rm3]
      simp
    · simp only
      have h6m : s5.regs 6 = m := by omega
      rw [key5 v ((v3 v).2 ⟨hv, hvb⟩), rm3, Function.update_of_ne (hKB v), h6m]
    · simp only
      rw [lo5 f (Or.inr fun v hv hJ => hf v ((v3 v).1 hv).1 ((v3 v).1 hv).2 hJ), rm3,
        Function.update_of_ne (hLB f)]
    · simp only
      rw [lo25 hs f (by omega) v ((v3 v).2 ⟨hv, hvb⟩) hJ, rm3, Function.update_of_ne (hKB v)]
  have hrest := X_seq hmark (X_seq h6 (triple_seq (triple_conseq hedge
    (fun st h => by subst h; exact einv_init G L (by simp [st3])) (fun _ _ h => h) le_rfl) hfin))
  exact triple_cost_mono hrest (by omega)

/-- **One round** (cost `≤ 44n + 94m + 48`). -/
theorem roundBody_triple {t : ℕ} (hok : L.ok n m w) (ht : t < n) :
    Triple w p ω (RInv G L t) roundBody
      (fun o st => o = .normal ∧ RInv G L (t + 1) st) (n * 44 + m * 94 + 48) := by
  refine X_of fun st0 hI => ?_
  have hok0 := hok
  obtain ⟨hV2, hVO, hO, hmK, hKA, hAL, hL, hn0⟩ := hok
  have hI0 := hI
  obtain ⟨⟨r0, r1, r10, r11, r12, r13, r14⟩, _⟩ := hI
  have h := triple_seq (scanInit_triple (w := w) (p := p) (ω := ω) (L := L) (st0 := st0) hn0)
    (triple_seq (scanLoop_triple r0 r10 r12 (by omega) (by omega))
      (roundRest_triple G L hok0 hI0 ht))
  exact triple_cost_mono h (by omega)

/-- **The round loop** (cost `≤ n (44n + 94m + 52) + 4`). -/
theorem roundLoop_triple (hok : L.ok n m w) :
    Triple w p ω (RInv G L 0) roundLoop
      (fun o st => o = .normal ∧ RInv G L n st) (n * (n * 44 + m * 94 + 52) + 4) := by
  have hw1 : 1 < 2 ^ w := by obtain ⟨_, _, _, _, _, _, _, hn⟩ := hok; omega
  have h := triple_loop (w := w) (p := p) (ω := ω)
    (I := fun k st => RInv G L (n - k) st ∧ k ≤ n)
    (e := .bin .lt (.reg 2) (.reg 0)) (body := roundBody) (b := n * 44 + m * 94 + 48)
    (fun k st hI => ⟨1, by
      obtain ⟨⟨⟨r0, _⟩, r2, _⟩, hk⟩ := hI
      have hlt : n - (k + 1) < n := by omega
      simp [Expr.eval, BinOp.eval, r0, r2, hlt, hw1], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨⟨⟨r0, _⟩, r2, _⟩, hk⟩ := hI
      simp [Expr.eval, BinOp.eval, r0, r2])
    (fun k => by
      refine X_of fun st hI => ?_
      have hk := hI.2
      have h := roundBody_triple (w := w) (p := p) (ω := ω) G L (t := n - (k + 1)) hok (by omega)
      refine triple_conseq h (fun s hs => hs ▸ hI.1) (fun o s ⟨ho, hs⟩ => ⟨ho, ?_, by omega⟩)
        le_rfl
      have : n - (k + 1) + 1 = n - k := by omega
      rw [this] at hs; exact hs) n
  refine triple_conseq h (fun st hst => ⟨by simpa using hst, le_rfl⟩)
    (fun o st ⟨ho, hI, _⟩ => ⟨ho, by simpa using hI⟩) ?_
  simp only [Expr.size]; ring_nf; omega

end Round

/-! ### Initialisation and the whole program -/

/-- Initialisation invariant with `k` vertices left, relative to the start state `s0`. -/
def IInv (s0 : State) (k : ℕ) (st : State) : Prop :=
  st.regs 3 + k = n ∧ (∀ r, r ≠ 3 → st.regs r = s0.regs r) ∧
    (∀ a, (∀ v : Fin n, a ≠ L.VB + v) → st.mem a = s0.mem a) ∧
    (∀ v : Fin n, (v : ℕ) < st.regs 3 → st.mem (L.VB + v) = 0) ∧
    (∀ a, (∀ v : Fin n, a ≠ L.KB + v) → st.rmem a = s0.rmem a) ∧
    (∀ v : Fin n, (v : ℕ) < st.regs 3 → st.rmem (L.KB + v) = 0)

lemma keyS_empty (v : Fin n) : keyS G ∅ v = 0 := by simp [keyS]

section Init

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem initBody_triple {s0 : State} (h10 : s0.regs 10 = L.VB) (h12 : s0.regs 12 = L.KB)
    (hV : L.VB + n < 2 ^ w) (hK : L.KB + n < 2 ^ w) (k : ℕ) :
    Triple w p ω (IInv (n := n) L s0 (k + 1)) initBody
      (fun o st => o = .normal ∧ IInv (n := n) L s0 k st) 16 := by
  refine X_of fun st hI => ?_
  obtain ⟨hc, hreg, hm, hv, hr, hk⟩ := hI
  obtain ⟨x, hx⟩ : ∃ x, st.regs 3 = x := ⟨_, rfl⟩
  have hxn : x < n := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have r10 : st.regs 10 = L.VB := (hreg 10 (by omega)).trans h10
  have r12 : st.regs 12 = L.KB := (hreg 12 (by omega)).trans h12
  have e1 : (at_ 10 3).eval w st = some (L.VB + x) := by
    simp [Expr.eval, BinOp.eval, at_, r10, hx, show L.VB + x < 2 ^ w by omega]
  let sA : State := { st with mem := Function.update st.mem (L.VB + x) 0,
                              touched := st.touch (L.VB + x) }
  have e2 : (at_ 12 3).eval w sA = some (L.KB + x) := by
    simp [sA, Expr.eval, BinOp.eval, at_, r12, hx, show L.KB + x < 2 ^ w by omega]
  let sB : State := { sA with rmem := Function.update sA.rmem (L.KB + x) 0,
                              touched := sA.touch (L.KB + x) }
  have e3 : (Expr.bin .add (.reg 3) (.const 1)).eval w sB = some (x + 1) := by
    simp [sB, sA, Expr.eval, BinOp.eval, hx, hw1, show x + 1 < 2 ^ w by omega]
  have h := X_seq (X_store (w := w) (p := p) (ω := ω) e1 (e := .const 0) (v := 0)
      (by simp [Expr.eval]))
    (X_seq (X_rstore (st := sA) e2 (e := .zero) (v := 0) (by simp [RExpr.eval]))
      (X_assign (st := sB) (r := 3) e3))
  refine X_fin h ⟨rfl, ?_⟩ (by simp [Expr.size, RExpr.size, at_])
  refine ⟨by simp; omega, fun r hr3 => by simp [sB, sA, hr3, hreg r hr3], fun a ha => ?_,
    fun v hvx => ?_, fun a ha => ?_, fun v hvx => ?_⟩
  · simp [sB, sA, Function.update_of_ne (ha ⟨x, hxn⟩), hm a ha]
  · simp only [Function.update_self] at hvx
    simp only [sB, sA]
    by_cases hvx' : (v : ℕ) = x
    · rw [hvx']; simp
    · have : L.VB + (v : ℕ) ≠ L.VB + x := by omega
      rw [Function.update_of_ne this]; exact hv v (by omega)
  · simp [sB, sA, Function.update_of_ne (ha ⟨x, hxn⟩), hr a ha]
  · simp only [Function.update_self] at hvx
    simp only [sB, sA]
    by_cases hvx' : (v : ℕ) = x
    · rw [hvx']; simp
    · have : L.KB + (v : ℕ) ≠ L.KB + x := by omega
      rw [Function.update_of_ne this]; exact hk v (by omega)

theorem initLoop_triple {s0 : State} (h0 : s0.regs 0 = n) (h10 : s0.regs 10 = L.VB)
    (h12 : s0.regs 12 = L.KB) (hV : L.VB + n < 2 ^ w) (hK : L.KB + n < 2 ^ w) :
    Triple w p ω (IInv (n := n) L s0 n) initLoop
      (fun o st => o = .normal ∧ IInv (n := n) L s0 0 st) (n * 20 + 4) := by
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := IInv (n := n) L s0)
    (e := .bin .lt (.reg 3) (.reg 0)) (body := initBody) (b := 16)
    (fun k st hI => ⟨1, by
      obtain ⟨hc, hreg, _⟩ := hI
      have r0 : st.regs 0 = n := (hreg 0 (by omega)).trans h0
      have hlt : st.regs 3 < n := by omega
      have : 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, r0, hlt, this], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨hc, hreg, _⟩ := hI
      have r0 : st.regs 0 = n := (hreg 0 (by omega)).trans h0
      have : st.regs 3 = n := by omega
      simp [Expr.eval, BinOp.eval, r0, this])
    (initBody_triple L h10 h12 hV hK) n
  exact triple_cost_mono h (by simp only [Expr.size]; omega)

/-- **The MA-ordering program on the machine.** From the input (registers holding `n`, `m` and
the base addresses, edge ends at `2j, 2j+1`, capacities at real addresses `j`), `maProg` halts
in a state satisfying the round invariant after all `n` rounds. Cost
`≤ n (44n + 94m + 52) + 20n + 15`. -/
theorem maProg_triple (hok : L.ok n m w) :
    Triple w p ω (fun st => Regs (n := n) (m := m) L st ∧ Data G st) maProg
      (fun o st => o = .normal ∧ RInv G L n st) (n * (n * 44 + m * 94 + 52) + n * 20 + 15) := by
  have hok0 := hok
  obtain ⟨hV2, hVO, hO, hmK, hKA, hAL, hL, hn0⟩ := hok
  refine X_of fun st ⟨hR, hD⟩ => ?_
  obtain ⟨r0, r1, r10, r11, r12, r13, r14⟩ := hR
  obtain ⟨hE, hcap⟩ := hD
  let s1 : State := { st with regs := Function.update st.regs 3 0 }
  have h1 : Triple w p ω (· = st) (.assign 3 (.const 0)) (fun o s => o = .normal ∧ s = s1) 2 := by
    simpa [Expr.size] using X_assign (w := w) (p := p) (ω := ω) (st := st) (r := 3)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have q : ∀ r, r ≠ 3 → s1.regs r = st.regs r := fun r h => by simp [s1, h]
  have hinit := initLoop_triple (w := w) (p := p) (ω := ω) (L := L) (s0 := s1)
    ((q 0 (by omega)).trans r0) ((q 10 (by omega)).trans r10) ((q 12 (by omega)).trans r12)
    (by omega) (by omega)
  have hrest : Triple w p ω (IInv (n := n) L s1 0) (.seq (.assign 2 (.const 0)) roundLoop)
      (fun o st => o = .normal ∧ RInv G L n st) (2 + (n * (n * 44 + m * 94 + 52) + 4) + 1) := by
    refine X_of fun s2 hI2 => ?_
    obtain ⟨hc2, hreg2, hm2, hv2, hr2, hk2⟩ := hI2
    let s3 : State := { s2 with regs := Function.update s2.regs 2 0 }
    have h3 : Triple w p ω (· = s2) (.assign 2 (.const 0)) (fun o s => o = .normal ∧ s = s3) 2 := by
      simpa [Expr.size] using X_assign (w := w) (p := p) (ω := ω) (st := s2) (r := 2)
        (e := .const 0) (v := 0) (by simp [Expr.eval])
    have q3 : ∀ r, r ≠ 2 → r ≠ 3 → s3.regs r = st.regs r := fun r a b => by
      simp [s3, a, hreg2 r b, q r b]
    have hflag : ∀ v : Fin n, s3.mem (L.VB + v) = 0 := fun v => hv2 v (by have := v.2; omega)
    have hvis : vis (n := n) L s3 = ∅ := by
      ext v; simp [vis, hflag v]
    have hR0 : RInv G L 0 s3 := by
      refine ⟨⟨(q3 0 (by omega) (by omega)).trans r0, (q3 1 (by omega) (by omega)).trans r1,
        (q3 10 (by omega) (by omega)).trans r10, (q3 11 (by omega) (by omega)).trans r11,
        (q3 12 (by omega) (by omega)).trans r12, (q3 13 (by omega) (by omega)).trans r13,
        (q3 14 (by omega) (by omega)).trans r14⟩, by simp [s3], Nat.zero_le n, ⟨fun j => ?_, fun j => ?_⟩,
        fun v => Or.inl (hflag v), by rw [hvis]; rfl, by simp [hvis], by simp [hvis],
        fun v _ => ?_, by simp [hvis], by simp [hvis], fun _ e x y _ _ hx => by simp [hvis] at hx⟩
      · have := j.2
        rw [show s3.mem = s2.mem from rfl, hm2 _ (fun v => by omega),
          hm2 _ (fun v => by omega)]
        exact hE j
      · rw [show s3.rmem = s2.rmem from rfl, hr2 _ (fun v => by have := j.2; omega)]
        exact hcap j
      · rw [hvis, keyS_empty]
        exact hk2 v (by have := v.2; omega)
    exact X_seq h3 (triple_conseq (roundLoop_triple G L hok0) (fun s hs => hs ▸ hR0)
      (fun _ _ h => h) le_rfl)
  have hI1 : IInv (n := n) L s1 n s1 :=
    ⟨by simp [s1], fun _ _ => rfl, fun _ _ => rfl, fun v hv => by simp [s1] at hv,
      fun _ _ => rfl, fun v hv => by simp [s1] at hv⟩
  have h := X_seq h1 (triple_seq (triple_conseq hinit (fun s hs => hs ▸ hI1) (fun _ _ h => h)
    le_rfl) hrest)
  exact triple_cost_mono h (by ring_nf; omega)

end Init

/-! ### What the final state means -/

/-- The positions written by the program. -/
def ordOf (st : State) : Fin n → ℕ := fun v => st.mem (L.OB + v)

/-- **The MA order and certificate values after all rounds.** The positions form an injective
order with values `< n`, satisfying the MA property of `Section06.MAOrder`; the attachment of
every vertex is its key when scanned; and for a simple graph, the value recorded for every
non-loop pair is `ℓ_e` of the certificate (`Section06.lo`). -/
theorem rinv_final {st : State} (hI : RInv G L n st) :
    Function.Injective (ordOf (n := n) L st) ∧ (∀ v, ordOf (n := n) L st v < n) ∧
      MAOrder G (ordOf L st) ∧
      (∀ v : Fin n, st.rmem (L.AB + v) = Section06.key G (ordOf L st) (ordOf L st v) v) ∧
      (Simple G → ∀ e : Fin m, (G.ends e).1 ≠ (G.ends e).2 →
        st.rmem (L.LB + e) = Section06.lo G (ordOf L st) e) := by
  obtain ⟨_, _, _, _, _, hcard, hord, hinj, _, hatt, hMA, hloI⟩ := hI
  have hvis : vis (n := n) L st = univ := by
    apply eq_univ_of_card; rw [hcard, Fintype.card_fin]
  have hall : ∀ v, v ∈ vis (n := n) L st := fun v => hvis ▸ mem_univ v
  have hbef : ∀ x : Fin n, before L st x = univ.filter fun u => ordOf L st u < ordOf L st x := by
    intro x; unfold before; rw [hvis]; rfl
  refine ⟨fun u v h => hinj u (hall u) v (hall v) h, fun v => hord v (hall v), ?_, fun v => ?_,
    fun hs e hne => ?_⟩
  · intro i v u hv hu
    rw [key_eq_keyS, key_eq_keyS, ← hv, ← hbef v]
    exact hMA v (hall v) u (Or.inr (by unfold ordOf at hv hu; omega))
  · rw [key_eq_keyS, ← hbef v]; exact hatt v (hall v)
  · unfold Section06.lo
    rw [key_eq_keyS]
    rcases hlt : decide (ordOf L st (G.ends e).1 < ordOf L st (G.ends e).2) with _ | _
    · have h1 : ¬ ordOf L st (G.ends e).1 < ordOf L st (G.ends e).2 := by simpa using hlt
      have hE : earlier G (ordOf L st) e = (G.ends e).2 := by simp [earlier, h1]
      have hL' : later G (ordOf L st) e = (G.ends e).1 := by simp [later, h1]
      have h2 : ordOf L st (G.ends e).2 < ordOf L st (G.ends e).1 := by
        rcases Nat.lt_or_ge (ordOf L st (G.ends e).2) (ordOf L st (G.ends e).1) with h | h
        · exact h
        · exfalso; apply hne
          exact hinj _ (hall _) _ (hall _) (by unfold ordOf at h1 h; omega)
      rw [hE, hL', ← hbef]
      exact hloI hs e (G.ends e).2 (G.ends e).1 (Or.inr rfl) (Ne.symm hne) (hall _) (Or.inr h2)
    · have h1 : ordOf L st (G.ends e).1 < ordOf L st (G.ends e).2 := by simpa using hlt
      have hE : earlier G (ordOf L st) e = (G.ends e).1 := by simp [earlier, h1]
      have hL' : later G (ordOf L st) e = (G.ends e).2 := by simp [later, h1]
      rw [hE, hL', ← hbef]
      exact hloI hs e (G.ends e).1 (G.ends e).2 (Or.inl rfl) hne (hall _) (Or.inr h1)

/-- **The MA-ordering program is correct.** -/
theorem maProg_correct {w : ℕ} {p : Program} {ω : ℕ → Bool} (hok : L.ok n m w) :
    Triple w p ω (fun st => Regs (n := n) (m := m) L st ∧ Data G st) maProg
      (fun o st => o = .normal ∧
        Function.Injective (ordOf (n := n) L st) ∧ (∀ v, ordOf (n := n) L st v < n) ∧
        MAOrder G (ordOf L st) ∧
        (∀ v : Fin n, st.rmem (L.AB + v) = Section06.key G (ordOf L st) (ordOf L st v) v) ∧
        (Simple G → ∀ e : Fin m, (G.ends e).1 ≠ (G.ends e).2 →
          st.rmem (L.LB + e) = Section06.lo G (ordOf L st) e))
      (n * (n * 44 + m * 94 + 52) + n * 20 + 15) :=
  triple_conseq (maProg_triple G L hok) (fun _ h => h)
    (fun _ _ ⟨ho, hI⟩ => ⟨ho, rinv_final G L hI⟩) le_rfl

/-! ### The minimum weighted degree `δ` -/

/-- Weighted degree from the first `j` edges. -/
def degPart (v : Fin n) (j : ℕ) : ℝ :=
  ∑ f : Fin m, if G.Crosses {v} f ∧ (f : ℕ) < j then G.cap f else 0

lemma degPart_zero (v : Fin n) : degPart G v 0 = 0 := by simp [degPart]

lemma degPart_full (v : Fin n) : degPart G v m = G.cutCap {v} := by
  unfold degPart Multigraph.cutCap Multigraph.capOf Multigraph.boundary
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl (fun f _ => by simp [f.2])

lemma degPart_succ (v : Fin n) (j : ℕ) (hj : j < m) :
    degPart G v (j + 1) = degPart G v j +
      if G.Crosses {v} ⟨j, hj⟩ then G.cap ⟨j, hj⟩ else 0 := by
  unfold degPart
  have : ∀ f : Fin m, (if G.Crosses {v} f ∧ (f : ℕ) < j + 1 then G.cap f else 0) =
      (if G.Crosses {v} f ∧ (f : ℕ) < j then G.cap f else 0) +
        (if f = ⟨j, hj⟩ then (if G.Crosses {v} ⟨j, hj⟩ then G.cap ⟨j, hj⟩ else 0) else 0) := by
    intro f
    by_cases hf : f = ⟨j, hj⟩
    · subst hf; simp
    · have hf' : (f : ℕ) ≠ j := fun h => hf (Fin.ext h)
      have : (f : ℕ) < j + 1 ↔ (f : ℕ) < j := by omega
      simp [hf, this]
  rw [Finset.sum_congr rfl (fun f _ => this f), Finset.sum_add_distrib]
  simp

/-- `δ` programs. Real base `DB` of the degree array is in register `15`. -/
def dInitBody : Stmt := .seq (.rstore (at_ 15 3) .zero) (incr 3)
def dInit : Stmt := .loop (.bin .lt (.reg 3) (.reg 0)) dInitBody

/-- One edge: if its ends differ, add its capacity to both ends' degrees. -/
def dEdgeBody : Stmt :=
  .seq (.assign 7 (.load (.bin .add (.reg 6) (.reg 6))))
    (.seq (.assign 8 (.load (.bin .add (.bin .add (.reg 6) (.reg 6)) (.const 1))))
      (.seq (.cond (.bin .eq (.reg 7) (.reg 8)) .nop
          (.seq (.rstore (at_ 15 7) (.add (.load (at_ 15 7)) (.load (.reg 6))))
            (.rstore (at_ 15 8) (.add (.load (at_ 15 8)) (.load (.reg 6))))))
        (incr 6)))
def dEdge : Stmt := .loop (.bin .lt (.reg 6) (.reg 1)) dEdgeBody

/-- Running minimum in real register `0`. -/
def dMinBody : Stmt :=
  .seq (.cond (.rlt (.load (at_ 15 3)) (.reg 0)) (.rassign 0 (.load (at_ 15 3))) .nop) (incr 3)
def dMin : Stmt := .loop (.bin .lt (.reg 3) (.reg 0)) dMinBody

/-- **The minimum-degree program**: degrees, then their minimum in real register `0`. -/
def degProg : Stmt :=
  .seq (.assign 3 (.const 0)) (.seq dInit (.seq (.assign 6 (.const 0)) (.seq dEdge
    (.seq (.rassign 0 (.load (.reg 15))) (.seq (.assign 3 (.const 1)) dMin)))))

/-- Address constraints for `degProg` (degree array at real addresses `DB, …, DB+n−1`). -/
def DOk (n m DB w : ℕ) : Prop := 2 * m < 2 ^ w ∧ m ≤ DB ∧ DB + n < 2 ^ w ∧ 0 < n

section Deg

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Degree-initialisation invariant. -/
def DIInv (DB : ℕ) (s0 : State) (k : ℕ) (st : State) : Prop :=
  st.regs 3 + k = n ∧ (∀ r, r ≠ 3 → st.regs r = s0.regs r) ∧ st.mem = s0.mem ∧
    (∀ a, (∀ v : Fin n, a ≠ DB + v) → st.rmem a = s0.rmem a) ∧
    (∀ v : Fin n, (v : ℕ) < st.regs 3 → st.rmem (DB + v) = 0)

theorem dInitBody_triple {DB : ℕ} {s0 : State} (h15 : s0.regs 15 = DB) (hD : DB + n < 2 ^ w)
    (k : ℕ) :
    Triple w p ω (DIInv (n := n) DB s0 (k + 1)) dInitBody
      (fun o st => o = .normal ∧ DIInv (n := n) DB s0 k st) 10 := by
  refine X_of fun st hI => ?_
  obtain ⟨hc, hreg, hm, hr, hk⟩ := hI
  obtain ⟨x, hx⟩ : ∃ x, st.regs 3 = x := ⟨_, rfl⟩
  have hxn : x < n := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have r15 : st.regs 15 = DB := (hreg 15 (by omega)).trans h15
  have e1 : (at_ 15 3).eval w st = some (DB + x) := by
    simp [Expr.eval, BinOp.eval, at_, r15, hx, show DB + x < 2 ^ w by omega]
  let sA : State := { st with rmem := Function.update st.rmem (DB + x) 0,
                              touched := st.touch (DB + x) }
  have e2 : (Expr.bin .add (.reg 3) (.const 1)).eval w sA = some (x + 1) := by
    simp [sA, Expr.eval, BinOp.eval, hx, hw1, show x + 1 < 2 ^ w by omega]
  have h := X_seq (X_rstore (w := w) (p := p) (ω := ω) e1 (e := .zero) (v := 0)
      (by simp [RExpr.eval])) (X_assign (st := sA) (r := 3) e2)
  refine X_fin h ⟨rfl, ?_⟩ (by simp [Expr.size, RExpr.size, at_])
  refine ⟨by simp; omega, fun r hr3 => by simp [sA, hr3, hreg r hr3], hm, fun a ha => ?_,
    fun v hvx => ?_⟩
  · simp [sA, Function.update_of_ne (ha ⟨x, hxn⟩), hr a ha]
  · simp only [Function.update_self] at hvx
    simp only [sA]
    by_cases hvx' : (v : ℕ) = x
    · rw [hvx']; simp
    · have : DB + (v : ℕ) ≠ DB + x := by omega
      rw [Function.update_of_ne this]; exact hk v (by omega)

/-- Degree-pass invariant. -/
def DEInv (DB : ℕ) (s0 : State) (k : ℕ) (st : State) : Prop :=
  st.regs 6 + k = m ∧ (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → st.regs r = s0.regs r) ∧ st.mem = s0.mem ∧
    (∀ a, (∀ v : Fin n, a ≠ DB + v) → st.rmem a = s0.rmem a) ∧
    (∀ v : Fin n, st.rmem (DB + v) = degPart G v (st.regs 6))

theorem dEdgeBody_triple {DB : ℕ} {s0 : State} (hok : DOk n m DB w) (h15 : s0.regs 15 = DB)
    (hE : EdgesIn G s0.mem) (hcap : ∀ j : Fin m, s0.rmem j = G.cap j) (k : ℕ) :
    Triple w p ω (DEInv G DB s0 (k + 1)) dEdgeBody
      (fun o st => o = .normal ∧ DEInv G DB s0 k st) 50 := by
  obtain ⟨h2m, hmD, hD, hn0⟩ := hok
  refine X_of fun st hI => ?_
  obtain ⟨hc, hreg, hm, hr, hdeg⟩ := hI
  obtain ⟨j, hj6⟩ : ∃ j, st.regs 6 = j := ⟨_, rfl⟩
  have hjm : j < m := by omega
  let jf : Fin m := ⟨j, hjm⟩
  have hw1 : 1 < 2 ^ w := by omega
  have r15 : st.regs 15 = DB := (hreg 15 (by omega) (by omega) (by omega)).trans h15
  rcases hxy : G.ends jf with ⟨x, y⟩
  have hEj := hE jf
  rw [hxy] at hEj
  have hjj : j + j < 2 ^ w := by omega
  have hjj1 : j + j + 1 < 2 ^ w := by omega
  have hj1 : j + 1 < 2 ^ w := by omega
  have ex : (Expr.load (.bin .add (.reg 6) (.reg 6))).eval w st = some (x : ℕ) := by
    have : st.mem (j + j) = x := by rw [hm, ← two_mul]; exact hEj.1
    simp [Expr.eval, BinOp.eval, hj6, hjj, this]
  let sa : State := { st with regs := Function.update st.regs 7 x }
  have ey : (Expr.load (.bin .add (.bin .add (.reg 6) (.reg 6)) (.const 1))).eval w sa =
      some (y : ℕ) := by
    have : st.mem (j + j + 1) = y := by rw [hm, ← two_mul]; exact hEj.2
    simp [sa, Expr.eval, BinOp.eval, hj6, hjj, hjj1, hw1, this]
  let sb : State := { sa with regs := Function.update sa.regs 8 y }
  have hA : Triple w p ω (· = st) (.assign 7 (.load (.bin .add (.reg 6) (.reg 6))))
      (fun o s => o = .normal ∧ s = sa) 5 := by
    simpa [Expr.size] using X_assign (w := w) (p := p) (ω := ω) (r := 7) ex
  have hB : Triple w p ω (· = sa)
      (.assign 8 (.load (.bin .add (.bin .add (.reg 6) (.reg 6)) (.const 1))))
      (fun o s => o = .normal ∧ s = sb) 7 := by
    simpa [Expr.size] using X_assign (w := w) (p := p) (ω := ω) (r := 8) ey
  have hcj : st.rmem j = G.cap jf := by
    rw [hr j (fun v => by omega)]; exact hcap jf
  have hinc : ∀ s : State, s.regs 6 = j → Triple w p ω (· = s) (incr 6)
      (fun o s' => o = .normal ∧ s' = { s with regs := Function.update s.regs 6 (j + 1) }) 4 := by
    intro s hs
    have e : (Expr.bin .add (.reg 6) (.const 1)).eval w s = some (j + 1) := by
      simp [Expr.eval, BinOp.eval, hs, hj1, hw1]
    simpa [incr, Expr.size] using X_assign (w := w) (p := p) (ω := ω) (r := 6) e
  have hxn := x.2
  have hyn := y.2
  have hregs : ∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → (Function.update sb.regs 6 (j + 1)) r = s0.regs r := by
    intro r a b c; simp [sb, sa, a, b, c, hreg r a b c]
  have hcr : ∀ v : Fin n, G.Crosses {v} jf ↔ ((x = v) ≠ (y = v)) := by
    intro v; simp [Multigraph.Crosses, hxy]
  by_cases hxyeq : x = y
  · have e : (Expr.bin .eq (.reg 7) (.reg 8)).eval w sb = some 1 := by
      simp [sb, sa, Expr.eval, BinOp.eval, hxyeq, hw1]
    have hall : Triple w p ω (· = st) dEdgeBody _ _ :=
      X_seq hA (X_seq hB (X_seq (X_condT e one_ne_zero X_nop) (hinc sb (by simp [sb, sa, hj6]))))
    refine X_fin hall ⟨rfl, by simp; omega, hregs, by simp [sb, sa, hm], fun a ha => ?_,
      fun v => ?_⟩ (by simp [Expr.size])
    · simp [sb, sa, hr a ha]
    · simp only [sb, sa, Function.update_self]
      rw [degPart_succ G v j hjm, hdeg v, hj6]
      have : ¬ G.Crosses {v} jf := by rw [hcr, hxyeq]; simp
      simp [jf] at this ⊢; simp [this]
  · have hxy' : (x : ℕ) ≠ y := fun h => hxyeq (Fin.ext h)
    have e : (Expr.bin .eq (.reg 7) (.reg 8)).eval w sb = some 0 := by
      simp [sb, sa, Expr.eval, BinOp.eval, hxy']
    have e1 : (at_ 15 7).eval w sb = some (DB + x) := by
      simp [sb, sa, Expr.eval, BinOp.eval, at_, r15, show DB + (x : ℕ) < 2 ^ w by omega]
    have e1' : (RExpr.add (.load (at_ 15 7)) (.load (.reg 6))).eval w sb =
        some (st.rmem (DB + x) + st.rmem j) := by
      simp [sb, sa, RExpr.eval, Expr.eval, BinOp.eval, at_, r15, hj6,
        show DB + (x : ℕ) < 2 ^ w by omega]
    let vx : ℝ := st.rmem (DB + x) + st.rmem j
    let sc : State := { sb with rmem := Function.update sb.rmem (DB + x) vx,
                                touched := sb.touch (DB + x) }
    have hne : DB + (y : ℕ) ≠ DB + x := by omega
    have hjD : j ≠ DB + x := by omega
    have e2 : (at_ 15 8).eval w sc = some (DB + y) := by
      simp [sc, sb, sa, Expr.eval, BinOp.eval, at_, r15, show DB + (y : ℕ) < 2 ^ w by omega]
    have e2' : (RExpr.add (.load (at_ 15 8)) (.load (.reg 6))).eval w sc =
        some (st.rmem (DB + y) + st.rmem j) := by
      simp [sc, sb, sa, RExpr.eval, Expr.eval, BinOp.eval, at_, r15, hj6,
        show DB + (y : ℕ) < 2 ^ w by omega, Function.update_of_ne hne, Function.update_of_ne hjD]
    let vy : ℝ := st.rmem (DB + y) + st.rmem j
    let sd : State := { sc with rmem := Function.update sc.rmem (DB + y) vy,
                                touched := sc.touch (DB + y) }
    have hall : Triple w p ω (· = st) dEdgeBody _ _ :=
      X_seq hA (X_seq hB (X_seq (X_condF e (X_seq (X_rstore e1 e1') (X_rstore (st := sc) e2 e2')))
        (hinc sd (by simp [sd, sc, sb, sa, hj6]))))
    refine X_fin hall ⟨rfl, by simp; omega, fun r a b c => by simpa [sd, sc] using hregs r a b c,
      by simp [sd, sc, sb, sa, hm], fun a ha => ?_, fun v => ?_⟩
      (by simp [Expr.size, RExpr.size, at_])
    · simp [sd, sc, sb, sa, Function.update_of_ne (ha x), Function.update_of_ne (ha y), hr a ha]
    · simp only [sd, sc, sb, sa, vx, vy, Function.update_self]
      rw [degPart_succ G v j hjm]
      by_cases hvy : v = y
      · subst hvy
        rw [Function.update_self, hdeg, hj6, hcj]
        have : G.Crosses {v} jf := by rw [hcr]; simp [hxyeq]
        simp [jf] at this ⊢; simp [this]
      · have hne2 : DB + (v : ℕ) ≠ DB + y := fun h => hvy (Fin.ext (by omega))
        rw [Function.update_of_ne hne2]
        by_cases hvx : v = x
        · subst hvx
          rw [Function.update_self, hdeg, hj6, hcj]
          have : G.Crosses {v} jf := by rw [hcr]; simp [Ne.symm hxyeq]
          simp [jf] at this ⊢; simp [this]
        · have hne1 : DB + (v : ℕ) ≠ DB + x := fun h => hvx (Fin.ext (by omega))
          rw [Function.update_of_ne hne1, hdeg, hj6]
          have : ¬ G.Crosses {v} jf := by
            rw [hcr]; simp [Ne.symm hvx, Ne.symm hvy]
          simp [jf] at this ⊢; simp [this]

theorem dInit_triple {DB : ℕ} {s0 : State} (h0 : s0.regs 0 = n) (h15 : s0.regs 15 = DB)
    (hD : DB + n < 2 ^ w) :
    Triple w p ω (DIInv (n := n) DB s0 n) dInit
      (fun o st => o = .normal ∧ DIInv (n := n) DB s0 0 st) (n * 14 + 4) := by
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := DIInv (n := n) DB s0)
    (e := .bin .lt (.reg 3) (.reg 0)) (body := dInitBody) (b := 10)
    (fun k st hI => ⟨1, by
      obtain ⟨hc, hreg, _⟩ := hI
      have r0 : st.regs 0 = n := (hreg 0 (by omega)).trans h0
      have hlt : st.regs 3 < n := by omega
      have : 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, r0, hlt, this], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨hc, hreg, _⟩ := hI
      have r0 : st.regs 0 = n := (hreg 0 (by omega)).trans h0
      have : st.regs 3 = n := by omega
      simp [Expr.eval, BinOp.eval, r0, this])
    (dInitBody_triple h15 hD) n
  exact triple_cost_mono h (by simp only [Expr.size]; omega)

theorem dEdge_triple {DB : ℕ} {s0 : State} (hok : DOk n m DB w) (h1 : s0.regs 1 = m)
    (h15 : s0.regs 15 = DB) (hE : EdgesIn G s0.mem) (hcap : ∀ j : Fin m, s0.rmem j = G.cap j) :
    Triple w p ω (DEInv G DB s0 m) dEdge
      (fun o st => o = .normal ∧ DEInv G DB s0 0 st) (m * 54 + 4) := by
  have hw1 : 1 < 2 ^ w := by obtain ⟨_, _, _, hn⟩ := hok; omega
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := DEInv G DB s0)
    (e := .bin .lt (.reg 6) (.reg 1)) (body := dEdgeBody) (b := 50)
    (fun k st hI => ⟨1, by
      obtain ⟨hc, hreg, _⟩ := hI
      have r1 : st.regs 1 = m := (hreg 1 (by omega) (by omega) (by omega)).trans h1
      have hlt : st.regs 6 < m := by omega
      simp [Expr.eval, BinOp.eval, r1, hlt, hw1], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨hc, hreg, _⟩ := hI
      have r1 : st.regs 1 = m := (hreg 1 (by omega) (by omega) (by omega)).trans h1
      have : st.regs 6 = m := by omega
      simp [Expr.eval, BinOp.eval, r1, this])
    (dEdgeBody_triple G hok h15 hE hcap) m
  exact triple_cost_mono h (by simp only [Expr.size]; omega)

/-- Running-minimum invariant (`D v` is the degree array). -/
def MnInv (DB : ℕ) (s0 : State) (k : ℕ) (st : State) : Prop :=
  st.regs 3 + k = n ∧ 1 ≤ st.regs 3 ∧ (∀ r, r ≠ 3 → st.regs r = s0.regs r) ∧ st.mem = s0.mem ∧
    st.rmem = s0.rmem ∧
    (∃ v0 : Fin n, (v0 : ℕ) < st.regs 3 ∧ st.rregs 0 = s0.rmem (DB + v0)) ∧
    ∀ v : Fin n, (v : ℕ) < st.regs 3 → st.rregs 0 ≤ s0.rmem (DB + v)

theorem dMinBody_triple {DB : ℕ} {s0 : State} (h15 : s0.regs 15 = DB) (hD : DB + n < 2 ^ w)
    (k : ℕ) :
    Triple w p ω (MnInv (n := n) DB s0 (k + 1)) dMinBody
      (fun o st => o = .normal ∧ MnInv (n := n) DB s0 k st) 20 := by
  refine X_of fun st hI => ?_
  obtain ⟨hc, h1, hreg, hm, hr, ⟨v0, hv0, hcur⟩, hle⟩ := hI
  obtain ⟨x, hx⟩ : ∃ x, st.regs 3 = x := ⟨_, rfl⟩
  have hxn : x < n := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hw1
    · exact h
  have r15 : st.regs 15 = DB := (hreg 15 (by omega)).trans h15
  have hdx : DB + x < 2 ^ w := by omega
  have ld : (RExpr.load (at_ 15 3)).eval w st = some (s0.rmem (DB + x)) := by
    simp [RExpr.eval, Expr.eval, BinOp.eval, at_, r15, hx, hdx, hr]
  have hinc : ∀ s : State, s.regs 3 = x → Triple w p ω (· = s) (incr 3)
      (fun o s' => o = .normal ∧ s' = { s with regs := Function.update s.regs 3 (x + 1) }) 4 := by
    intro s hs
    have e : (Expr.bin .add (.reg 3) (.const 1)).eval w s = some (x + 1) := by
      simp [Expr.eval, BinOp.eval, hs, hw1, show x + 1 < 2 ^ w by omega]
    simpa [incr, Expr.size] using X_assign (w := w) (p := p) (ω := ω) (r := 3) e
  let xf : Fin n := ⟨x, hxn⟩
  by_cases hlt : s0.rmem (DB + x) < st.rregs 0
  · have e : (Expr.rlt (.load (at_ 15 3)) (.reg 0)).eval w st = some 1 := by
      simp [Expr.eval, RExpr.eval, BinOp.eval, at_, r15, hx, hdx, hr, hlt, hw0]
    let sA : State := { st with rregs := Function.update st.rregs 0 (s0.rmem (DB + x)) }
    have hA : Triple w p ω (· = st) (.rassign 0 (.load (at_ 15 3)))
        (fun o s => o = .normal ∧ s = sA) 5 := by
      have := triple_conseq (triple_rassign (w := w) (p := p) (ω := ω) 0 (.load (at_ 15 3))
        (fun o s => o = .normal ∧ s = sA)) (fun s (hs : s = st) => by subst hs; exact ⟨_, ld, rfl, rfl⟩)
        (fun _ _ h => h) le_rfl
      simpa [RExpr.size, Expr.size, at_] using this
    have hall : Triple w p ω (· = st) dMinBody _ _ :=
      X_seq (X_condT e one_ne_zero hA) (hinc sA (by simp [sA, hx]))
    refine X_fin hall ⟨rfl, ?_⟩ (by simp [Expr.size, RExpr.size, at_])
    refine ⟨by simp [sA]; omega, by simp, fun r hr3 => by simp [sA, hr3, hreg r hr3], hm, hr,
      ⟨xf, by simp [sA, xf], by simp [sA, xf]⟩, fun v hv => ?_⟩
    simp only [sA, Function.update_self] at hv ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | hv
    · exact hlt.le.trans (hle v (by omega))
    · have : v = xf := Fin.ext hv
      rw [this]
  · have e : (Expr.rlt (.load (at_ 15 3)) (.reg 0)).eval w st = some 0 := by
      simp [Expr.eval, RExpr.eval, BinOp.eval, at_, r15, hx, hdx, hr, hlt, hw0]
    have hall : Triple w p ω (· = st) dMinBody _ _ :=
      X_seq (X_condF e X_nop) (hinc st hx)
    refine X_fin hall ⟨rfl, ?_⟩ (by simp [Expr.size, RExpr.size, at_])
    refine ⟨by simp; omega, by simp, fun r hr3 => by simp [hr3, hreg r hr3], hm, hr,
      ⟨v0, by simp; omega, by simpa using hcur⟩, fun v hv => ?_⟩
    simp only [Function.update_self] at hv ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | hv
    · exact hle v (by omega)
    · have : (v : ℕ) = x := hv
      rw [this]; exact not_lt.1 hlt

theorem dMin_triple {DB : ℕ} {s0 : State} (h0 : s0.regs 0 = n) (h15 : s0.regs 15 = DB)
    (hD : DB + n < 2 ^ w) :
    Triple w p ω (MnInv (n := n) DB s0 (n - 1)) dMin
      (fun o st => o = .normal ∧ MnInv (n := n) DB s0 0 st) (n * 24 + 4) := by
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := MnInv (n := n) DB s0)
    (e := .bin .lt (.reg 3) (.reg 0)) (body := dMinBody) (b := 20)
    (fun k st hI => ⟨1, by
      obtain ⟨hc, _, hreg, _⟩ := hI
      have r0 : st.regs 0 = n := (hreg 0 (by omega)).trans h0
      have hlt : st.regs 3 < n := by omega
      have : 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, r0, hlt, this], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨hc, _, hreg, _⟩ := hI
      have r0 : st.regs 0 = n := (hreg 0 (by omega)).trans h0
      have : st.regs 3 = n := by omega
      simp [Expr.eval, BinOp.eval, r0, this])
    (dMinBody_triple h15 hD) (n - 1)
  exact triple_cost_mono h (by simp only [Expr.size]; omega)

/-- **The minimum-degree program is correct.** From the input (registers `0 = n`, `1 = m`,
`15 = DB`, edge ends at `2j, 2j+1`, capacities at real addresses `j`), `degProg` halts with the
weighted degree `c(δ({v}))` of every vertex at real address `DB + v`, and real register `0` holds
`δ = min_v c(δ({v}))` (attained at some vertex). Cost `≤ 14n + 54m + 24n + 40`. -/
theorem degProg_triple {DB : ℕ} (hok : DOk n m DB w) :
    Triple w p ω (fun st => st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 15 = DB ∧
        EdgesIn G st.mem ∧ ∀ j : Fin m, st.rmem j = G.cap j) degProg
      (fun o st => o = .normal ∧ (∀ v : Fin n, st.rmem (DB + v) = G.cutCap {v}) ∧
        (∃ v0 : Fin n, st.rregs 0 = G.cutCap {v0}) ∧ ∀ v : Fin n, st.rregs 0 ≤ G.cutCap {v})
      (n * 14 + m * 54 + n * 24 + 40) := by
  have hok0 := hok
  obtain ⟨h2m, hmD, hD, hn0⟩ := hok
  have hw1 : 1 < 2 ^ w := by omega
  refine X_of fun st ⟨r0, r1, r15, hE, hcap⟩ => ?_
  let s1 : State := { st with regs := Function.update st.regs 3 0 }
  have h1 : Triple w p ω (· = st) (.assign 3 (.const 0)) (fun o s => o = .normal ∧ s = s1) 2 := by
    simpa [Expr.size] using X_assign (w := w) (p := p) (ω := ω) (st := st) (r := 3)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have q1 : ∀ r, r ≠ 3 → s1.regs r = st.regs r := fun r h => by simp [s1, h]
  have hI1 : DIInv (n := n) DB s1 n s1 :=
    ⟨by simp [s1], fun _ _ => rfl, rfl, fun _ _ => rfl, fun v hv => by simp [s1] at hv⟩
  have hinit := dInit_triple (w := w) (p := p) (ω := ω) (s0 := s1) ((q1 0 (by omega)).trans r0)
    ((q1 15 (by omega)).trans r15) hD
  have hrest : Triple w p ω (DIInv (n := n) DB s1 0)
      (.seq (.assign 6 (.const 0)) (.seq dEdge
        (.seq (.rassign 0 (.load (.reg 15))) (.seq (.assign 3 (.const 1)) dMin))))
      (fun o st => o = .normal ∧ (∀ v : Fin n, st.rmem (DB + v) = G.cutCap {v}) ∧
        (∃ v0 : Fin n, st.rregs 0 = G.cutCap {v0}) ∧ ∀ v : Fin n, st.rregs 0 ≤ G.cutCap {v})
      (2 + ((m * 54 + 4) + (3 + (2 + (n * 24 + 4) + 1) + 1) + 1) + 1) := by
    refine X_of fun s2 ⟨hc2, hreg2, hm2, hr2, hk2⟩ => ?_
    let s3 : State := { s2 with regs := Function.update s2.regs 6 0 }
    have h3 : Triple w p ω (· = s2) (.assign 6 (.const 0)) (fun o s => o = .normal ∧ s = s3) 2 := by
      simpa [Expr.size] using X_assign (w := w) (p := p) (ω := ω) (st := s2) (r := 6)
        (e := .const 0) (v := 0) (by simp [Expr.eval])
    have q3 : ∀ r, r ≠ 3 → r ≠ 6 → s3.regs r = st.regs r := fun r a b => by
      simp [s3, b, hreg2 r a, q1 r a]
    have hE3 : DEInv G DB s3 m s3 := ⟨by simp [s3], fun _ _ _ _ => rfl, rfl, fun _ _ => rfl,
      fun v => by simp only [s3, Function.update_self, degPart_zero]; exact hk2 v (by omega)⟩
    have hedge := dEdge_triple (w := w) (p := p) (ω := ω) G hok0
      ((q3 1 (by omega) (by omega)).trans r1) ((q3 15 (by omega) (by omega)).trans r15)
      (by simp only [s3]; rw [hm2]; exact hE)
      (fun j => by
        simp only [s3]; rw [hr2 j (fun v => by have := j.2; omega)]; simp [s1, hcap])
    have hfin : Triple w p ω (DEInv G DB s3 0)
        (.seq (.rassign 0 (.load (.reg 15))) (.seq (.assign 3 (.const 1)) dMin))
        (fun o st => o = .normal ∧ (∀ v : Fin n, st.rmem (DB + v) = G.cutCap {v}) ∧
          (∃ v0 : Fin n, st.rregs 0 = G.cutCap {v0}) ∧ ∀ v : Fin n, st.rregs 0 ≤ G.cutCap {v})
        (3 + (2 + (n * 24 + 4) + 1) + 1) := by
      refine X_of fun s4 ⟨hc4, hreg4, hm4, hr4, hdeg4⟩ => ?_
      have r415 : s4.regs 15 = DB := by
        rw [hreg4 15 (by omega) (by omega) (by omega), q3 15 (by omega) (by omega), r15]
      have h46 : s4.regs 6 = m := by omega
      have hdeg : ∀ v : Fin n, s4.rmem (DB + v) = G.cutCap {v} := fun v => by
        rw [hdeg4 v, h46, degPart_full]
      let s5 : State := { s4 with rregs := Function.update s4.rregs 0 (s4.rmem DB) }
      have h5 : Triple w p ω (· = s4) (.rassign 0 (.load (.reg 15)))
          (fun o s => o = .normal ∧ s = s5) 3 := by
        have := triple_conseq (triple_rassign (w := w) (p := p) (ω := ω) 0 (.load (.reg 15))
          (fun o s => o = .normal ∧ s = s5)) (fun s (hs : s = s4) => by
            subst hs; exact ⟨_, by simp [RExpr.eval, Expr.eval, r415], rfl, rfl⟩)
          (fun _ _ h => h) le_rfl
        simpa [RExpr.size, Expr.size] using this
      let s6 : State := { s5 with regs := Function.update s5.regs 3 1 }
      have h6 : Triple w p ω (· = s5) (.assign 3 (.const 1)) (fun o s => o = .normal ∧ s = s6) 2 := by
        simpa [Expr.size] using X_assign (w := w) (p := p) (ω := ω) (st := s5) (r := 3)
          (e := .const 1) (v := 1) (by simp [Expr.eval, hw1])
      let v00 : Fin n := ⟨0, hn0⟩
      have hM6 : MnInv (n := n) DB s6 (n - 1) s6 := by
        refine ⟨by simp [s6]; omega, by simp [s6], fun _ _ => rfl, rfl, rfl,
          ⟨v00, by simp [s6, v00], by simp [s6, s5, v00]⟩, fun v hv => ?_⟩
        have : v = v00 := Fin.ext (by simp [s6] at hv; simp [v00]; omega)
        subst this; simp [s6, s5, v00]
      have hmin := dMin_triple (w := w) (p := p) (ω := ω) (s0 := s6)
        (by simp [s6, s5]; rw [hreg4 0 (by omega) (by omega) (by omega),
          q3 0 (by omega) (by omega), r0])
        (by simp [s6, s5, r415]) hD
      refine X_seq h5 (X_seq h6 (triple_conseq hmin (fun s hs => hs ▸ hM6) ?_ le_rfl))
      rintro o s7 ⟨ho, hc7, _, _, hm7, hr7, ⟨v0, _, hcur⟩, hle⟩
      have hr6 : s6.rmem = s4.rmem := rfl
      refine ⟨ho, fun v => by rw [hr7, hr6, hdeg], ⟨v0, by rw [hcur, hr6, hdeg]⟩, fun v => ?_⟩
      rw [← hdeg v, ← hr6]; exact hle v (by omega)
    exact X_seq h3 (triple_seq (triple_conseq hedge (fun s hs => hs ▸ hE3) (fun _ _ h => h)
      le_rfl) hfin)
  have h := X_seq h1 (triple_seq (triple_conseq hinit (fun s hs => hs ▸ hI1) (fun _ _ h => h)
    le_rfl) hrest)
  exact triple_cost_mono h (by omega)

end Deg

end

end ExactMinCut.Model.Programs.MAOrd

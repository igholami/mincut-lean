import Mathlib
import ExactMinCut.Section06.CompletedPrefix
import ExactMinCut.Section06.BaseTreeProgram
import ExactMinCut.Section06.ScaleChain

/-!
# Section 6 after the forests, on the machine: the completed prefix and the returned tree

Paper reference: §6.3 (end): "The algorithm chooses a fresh uniform member of the actually completed
prefix; an empty prefix returns the stored tree." The faithful Section 6 procedure is `fullAlg`
(`CompletedPrefix.lean`), whose returned tree is `treeAlg T₀`.

**What this file proves.**
* `tailAlg_map_tree`, `fullAlg_tree`: the returned tree of `fullAlg` has law
  `joint.bind (fun p => condTree p.2)`, where `condTree st` is the tail law with prefix length
  `kStar st` (or the point mass at the stored tree when `kStar st = 0`). So, given the forest
  state, the tree depends on the forests only through `kStar` and the forests themselves.
* `deficit_zero_iff`, `kStar_eq_of_scan`: on reachable states with `ForestInv`, a prefix is complete
  iff each of its forests has exactly `n − 1` edges; hence `kStar` is the first index (capped at
  `L`) whose forest has a different number of edges — computable by a scan.
* **The machine.** `kStarProg` scans the forest-flag blocks `A + j m + g` (the layout of the
  union–find encoding `EncU` that `BaseProgram.baseProg` leaves) and writes `kStar` into register 64,
  the prefix-length register of `BaseTreeProgram.tailProg`. `kLoop_run`, `kStarProg_run`: it halts,
  writes the scan result, changes no memory, no stream position and no register outside
  `{64, 110, …, 115}`.
* `branchProg = kStarProg; (if r64 ≠ 0 then tailProg else nop)`.
  **`branchProg_law`**: from a memory encoding a reachable forest state `s` (flags as `EncU` stores
  them) with the stored tree's flags in the output region, the machine's returned tree has
  **exactly** the law `condTree s` — the conditional law of `fullAlg`'s returned tree given `s`.

**Not covered here** (stated honestly): the machine chaining of `baseProg` (forest process, exact
law `lawAt`, `BaseProgram.base_law`) with `branchProg` — this needs the register/memory plumbing
between the two programs and a sequential-composition law over the shared bit stream; the scale
chain (`ScaleChain.chProg`) and the `lo`/`hi` bridge from `MAOrder`; computing the stored tree on the
machine (its flags are an input). So the composed `fullAlg` law is established on the machine only
stage by stage: forests (`base_law`), and everything after the forests (`branchProg_law`).
-/

namespace ExactMinCut.Section06.BaseFull

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability
  MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ## The conditional law of the returned tree -/

section Pure

variable {V E O S : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
  [Fintype O]
variable (G : Multigraph V E) (L : ℕ) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
  (hsurj : Function.Surjective pair)

/-- **The conditional law of the returned tree given the forest state**: a uniform member of the
completed prefix with proportional representatives, or the stored tree. -/
def condTree (T₀ : Finset O) (st : PState E) : PMF (Finset O) :=
  if 0 < kStar G L st then
    (idxLaw (kStar G L st)).bind fun j => (repLaw hc hsurj).map fun r => (st.acc j).image r
  else PMF.pure T₀

/-- The tail of the algorithm's procedure, read as its returned tree. -/
theorem tailAlg_map_tree (T₀ : Finset O) (p : S × PState E) :
    (tailAlg G L hc hsurj p).map (treeAlg G L T₀) = condTree G L hc hsurj T₀ p.2 := by
  unfold tailAlg condTree
  rw [PMF.map_bind]
  split_ifs with hk
  · congr 1
    funext j
    rw [PMF.map_comp]
    congr 1
    funext r
    simp [treeAlg, hk, tree]
  · have : ∀ j, ((repLaw hc hsurj).map fun r => (⟨p.1, p.2, j, r⟩ : Outcome S E O)).map
        (treeAlg G L T₀) = PMF.pure T₀ := by
      intro j
      rw [PMF.map_comp]
      have hf : (treeAlg G L T₀ ∘ fun r => (⟨p.1, p.2, j, r⟩ : Outcome S E O)) = fun _ => T₀ := by
        funext r; simp [treeAlg, hk]
      rw [hf]; exact PMF.map_const _ _
    simp_rw [this]
    exact PMF.bind_const _ _

variable {ord : V → ℕ} (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
  (hsimple : Simple G) (hV : 1 < Fintype.card V) (μS : PMF S) (Uof : S → ℝ) (hpos : ∀ s, 0 < Uof s)

/-- **The returned tree of the faithful Section 6 procedure**: the joint law of scale and forests,
followed by the conditional law `condTree` of the forests. -/
theorem fullAlg_tree (T₀ : Finset O) :
    (fullAlg G L hinj hloop hsimple hV μS Uof hpos hc hsurj).map (treeAlg G L T₀) =
      (joint G L hinj hloop hsimple hV μS Uof hpos).bind
        (fun p => condTree G L hc hsurj T₀ p.2) := by
  unfold fullAlg
  rw [PMF.map_bind]
  simp_rw [tailAlg_map_tree]

/-! ### The completed prefix by edge counts -/

variable {G L}

/-- **A prefix is complete iff each of its forests has `n − 1` edges** (reachable states). -/
lemma deficit_zero_iff {st : PState E} (hR : Reach G st) (hI : ForestInv G st) (i : ℕ) :
    deficit G st i = 0 ↔ ∀ j < i, (st.acc j).card = Fintype.card V - 1 := by
  unfold deficit
  rw [sum_eq_zero_iff]
  have hcnt : ∀ j, cnt G st j = compCount G (st.acc j) := fun j => by simp [cnt, hR.2]
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · have h1 := h j (mem_range.2 hj)
    rw [hcnt] at h1
    have hpos := compCount_pos (G := G) (st.acc j)
    have := (hI j).1
    omega
  · have h1 := h j (mem_range.1 hj)
    rw [hcnt]
    have hpos := compCount_pos (G := G) (st.acc j)
    have := (hI j).1
    omega

/-- **`kStar` is the scan result**: the first index (capped at `L`) whose forest does not have
`n − 1` edges. -/
lemma kStar_eq_of_scan {st : PState E} (hR : Reach G st) (hI : ForestInv G st) {j : ℕ}
    (hj : j ≤ L) (hall : ∀ i < j, (st.acc i).card = Fintype.card V - 1)
    (hstop : j = L ∨ (st.acc j).card ≠ Fintype.card V - 1) : kStar G L st = j := by
  unfold kStar
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hj, fun _ => (deficit_zero_iff hR hI j).2 hall, fun n' hn' hn'L hd => ?_⟩
  rcases hstop with rfl | hne
  · omega
  · exact hne ((deficit_zero_iff hR hI n').1 hd j hn')

end Pure

/-! ## The scan on the machine -/

section Machine

open ExactMinCut.Model ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section09.CountSampler
  ExactMinCut.Section09.CountSampler.Reader ExactMinCut.Section06.BaseTreeProgram

variable {w : ℕ} {p : Program}

/-- The flag expression: `1` iff word memory `A + j m + f` holds `1` (`A` in register `86`, `m` in
`77`, `j` in `110`, `f` in `113`). -/
def flagE : Expr :=
  .bin .eq (.load (.bin .add (.bin .add (.reg 86) (.bin .mul (.reg 110) (.reg 77))) (.reg 113)))
    (.const 1)

/-- One scan step. Registers: `110` = forest index `j`, `111` = `L`, `112` = `n − 1`,
`113` = flag position `f`, `114` = flag count, `115` = continue flag. -/
def kBody : Stmt :=
  .cond (.bin .lt (.reg 110) (.reg 111))
    (.cond (.bin .lt (.reg 113) (.reg 77))
      (.seq (.assign 114 (.bin .add (.reg 114) flagE))
        (.assign 113 (.bin .add (.reg 113) (.const 1))))
      (.cond (.bin .eq (.reg 114) (.reg 112))
        (.seq (.assign 110 (.bin .add (.reg 110) (.const 1)))
          (.seq (.assign 113 (.const 0)) (.assign 114 (.const 0))))
        (.assign 115 (.const 0))))
    (.assign 115 (.const 0))

def kLoop : Stmt := .loop (.reg 115) kBody

/-- **The completed-prefix scan**, result in register `64`. -/
def kStarProg : Stmt :=
  .seq (.assign 110 (.const 0)) (.seq (.assign 113 (.const 0)) (.seq (.assign 114 (.const 0))
    (.seq (.assign 115 (.const 1)) (.seq kLoop (.assign 64 (.reg 110))))))

/-- The number of `1`-flags among the first `f` positions of block `j`. -/
def cntR (M : ℕ → ℕ) (A m j f : ℕ) : ℕ := ((range f).filter fun g => M (A + j * m + g) = 1).card

lemma cntR_succ (M : ℕ → ℕ) (A m j f : ℕ) :
    cntR M A m j (f + 1) = cntR M A m j f + (if M (A + j * m + f) = 1 then 1 else 0) := by
  unfold cntR
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

/-- The scan invariant. -/
structure KInv (M : ℕ → ℕ) (A m L n1 j f : ℕ) (st : State) : Prop where
  r110 : st.regs 110 = j
  r111 : st.regs 111 = L
  r112 : st.regs 112 = n1
  r113 : st.regs 113 = f
  r114 : st.regs 114 = cntR M A m j f
  r115 : st.regs 115 = 1
  r86 : st.regs 86 = A
  r77 : st.regs 77 = m
  mem : st.mem = M
  jL : j ≤ L
  fm : f ≤ m
  all : ∀ i < j, cntR M A m i m = n1

/-- The scan's result: all earlier blocks complete, and stop at `L` or an incomplete block. -/
def KRes (M : ℕ → ℕ) (A m L n1 j : ℕ) : Prop :=
  j ≤ L ∧ (∀ i < j, cntR M A m i m = n1) ∧ (j = L ∨ cntR M A m j m ≠ n1)

lemma eval_flagE {M : ℕ → ℕ} {A m L n1 j f : ℕ} {st : State} (hI : KInv M A m L n1 j f st)
    (hb : A + j * m + f < 2 ^ w) (h1 : 1 < 2 ^ w) :
    flagE.eval w st = some (if M (A + j * m + f) = 1 then 1 else 0) := by
  have hjm : j * m < 2 ^ w := by omega
  have hA : A + j * m < 2 ^ w := by omega
  simp only [flagE, Expr.eval, hI.r86, hI.r110, hI.r77, hI.r113, BinOp.eval, hjm, hA, hb, h1,
    ite_true, Option.map_some, hI.mem]
  split_ifs <;> simp_all

/-- **The scan loop.** -/
theorem kLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} {M : ℕ → ℕ} {A m L n1 : ℕ}
    (hb : A + L * m + m + 1 < 2 ^ w) (hLw : L + 1 < 2 ^ w) :
    ∀ (r j f : ℕ) (st : State), KInv M A m L n1 j f st →
      (L - j) * (m + 2) + (m + 1 - f) ≤ r →
      ∃ st' c, Run w p kLoop st ω st' c ∧ KRes M A m L n1 (st'.regs 110) ∧
        c ≤ 100 * r + 100
  | 0, j, f, st, hI, hr => by
    have : m + 1 - f ≤ 0 := by omega
    have := hI.fm
    omega
  | r + 1, j, f, st, hI, hr => by
    have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    have hjm : j * m ≤ L * m := Nat.mul_le_mul_right _ hI.jL
    have hg : (Expr.reg 115).eval w st = some 1 := by simp [Expr.eval, hI.r115]
    by_cases hjL : j < L
    · have hg1 : (Expr.bin .lt (.reg 110) (.reg 111)).eval w st = some 1 := by
        simp [Expr.eval, BinOp.eval, hI.r110, hI.r111, hjL, h1]
      by_cases hfm : f < m
      · -- count one flag
        have hg2 : (Expr.bin .lt (.reg 113) (.reg 77)).eval w st = some 1 := by
          simp [Expr.eval, BinOp.eval, hI.r113, hI.r77, hfm, h1]
        have hjm' : (j + 1) * m ≤ L * m := Nat.mul_le_mul_right _ hjL
        have hfl := eval_flagE (w := w) hI (by rw [add_mul, one_mul] at hjm'; omega) h1
        have hcf : cntR M A m j f ≤ f := by
          unfold cntR; exact (card_filter_le _ _).trans (by simp)
        obtain ⟨v, hv⟩ : ∃ v, cntR M A m j f + (if M (A + j * m + f) = 1 then 1 else 0) = v :=
          ⟨_, rfl⟩
        have hvlt : v < 2 ^ w := by
          have : v ≤ f + 1 := by rw [← hv]; split_ifs <;> omega
          omega
        set t1 : State := { st with regs := Function.update st.regs 114 v } with ht1
        set t2 : State := { t1 with regs := Function.update t1.regs 113 (f + 1) } with ht2
        have q1 : Run w p (.assign 114 (.bin .add (.reg 114) flagE)) st ω t1
            ((Expr.bin .add (.reg 114) flagE).size + 1) :=
          Run.assign (by
            simp [Expr.eval, hI.r114, hfl, BinOp.eval, hv, hvlt])
        have q2 : Run w p (.assign 113 (.bin .add (.reg 113) (.const 1))) t1 ω t2 4 := by
          simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 113) (ω := ω) (st := t1)
            (e := .bin .add (.reg 113) (.const 1)) (v := f + 1)
            (by simp [Expr.eval, BinOp.eval, t1, hI.r113, h1, show f + 1 < 2 ^ w by omega])
        have hI2 : KInv M A m L n1 j (f + 1) t2 := by
          refine ⟨by simp [t2, t1, hI.r110], by simp [t2, t1, hI.r111], by simp [t2, t1, hI.r112],
            by simp [t2], ?_, by simp [t2, t1, hI.r115], by simp [t2, t1, hI.r86],
            by simp [t2, t1, hI.r77], by simp [t2, t1, hI.mem], hI.jL, by omega, hI.all⟩
          simp [t2, t1, cntR_succ, hv]
        obtain ⟨st', c', hr', hres, hc'⟩ := kLoop_run hw hb hLw r j (f + 1) t2 hI2 (by omega)
        have qb : Run w p kBody st ω t2 _ := Run.cond hg1 (Run.cond hg2 (q1.seq q2))
        refine ⟨st', _, Run.loop_iter hg one_ne_zero qb hr', hres, ?_⟩
        simp only [Expr.size, flagE] at hc' ⊢
        omega
      · have hf : f = m := by have := hI.fm; omega
        have hg2 : (Expr.bin .lt (.reg 113) (.reg 77)).eval w st = some 0 := by
          simp [Expr.eval, BinOp.eval, hI.r113, hI.r77, hfm]
        by_cases hc : cntR M A m j f = n1
        · -- the block is complete: next block
          have hg3 : (Expr.bin .eq (.reg 114) (.reg 112)).eval w st = some 1 := by
            simp [Expr.eval, BinOp.eval, hI.r114, hI.r112, hc, h1]
          set t1 : State := { st with regs := Function.update st.regs 110 (j + 1) } with ht1
          set t2 : State := { t1 with regs := Function.update t1.regs 113 0 } with ht2
          set t3 : State := { t2 with regs := Function.update t2.regs 114 0 } with ht3
          have q1 : Run w p (.assign 110 (.bin .add (.reg 110) (.const 1))) st ω t1 4 := by
            simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 110) (ω := ω) (st := st)
              (e := .bin .add (.reg 110) (.const 1)) (v := j + 1)
              (by
                have : j + 1 < 2 ^ w := by have := hI.jL; omega
                simp [Expr.eval, BinOp.eval, hI.r110, h1, this])
          have q2 : Run w p (.assign 113 (.const 0)) t1 ω t2 2 := by
            simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 113) (ω := ω) (st := t1)
              (e := .const 0) (v := 0) (by simp [Expr.eval, pow_pos])
          have q3 : Run w p (.assign 114 (.const 0)) t2 ω t3 2 := by
            simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 114) (ω := ω) (st := t2)
              (e := .const 0) (v := 0) (by simp [Expr.eval, pow_pos])
          have hI2 : KInv M A m L n1 (j + 1) 0 t3 := by
            refine ⟨by simp [t3, t2, t1], by simp [t3, t2, t1, hI.r111],
              by simp [t3, t2, t1, hI.r112], by simp [t3, t2], by simp [t3, cntR],
              by simp [t3, t2, t1, hI.r115], by simp [t3, t2, t1, hI.r86],
              by simp [t3, t2, t1, hI.r77], by simp [t3, t2, t1, hI.mem], by omega, by omega,
              fun i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
            · exact hI.all i hi
            · rw [hf] at hc; exact hc
          have hμ : (L - (j + 1)) * (m + 2) + (m + 1 - 0) ≤ r := by
            have e1 : L - j = (L - (j + 1)) + 1 := by omega
            rw [e1, add_mul, one_mul] at hr
            omega
          obtain ⟨st', c', hr', hres, hc'⟩ := kLoop_run hw hb hLw r (j + 1) 0 t3 hI2 hμ
          have qb : Run w p kBody st ω t3 _ :=
            Run.cond hg1 (Run.cond hg2 (Run.cond hg3 (q1.seq (q2.seq q3))))
          refine ⟨st', _, Run.loop_iter hg one_ne_zero qb hr', hres, ?_⟩
          simp only [Expr.size] at hc' ⊢
          omega
        · -- incomplete block: stop
          have hg3 : (Expr.bin .eq (.reg 114) (.reg 112)).eval w st = some 0 := by
            simp [Expr.eval, BinOp.eval, hI.r114, hI.r112, hc]
          set t1 : State := { st with regs := Function.update st.regs 115 0 } with ht1
          have q1 : Run w p (.assign 115 (.const 0)) st ω t1 2 := by
            simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 115) (ω := ω) (st := st)
              (e := .const 0) (v := 0) (by simp [Expr.eval, pow_pos])
          have hg' : (Expr.reg 115).eval w t1 = some 0 := by simp [Expr.eval, t1]
          have qb : Run w p kBody st ω t1 _ := Run.cond hg1 (Run.cond hg2 (Run.cond hg3 q1))
          refine ⟨t1, _, Run.loop_iter hg one_ne_zero qb (Run.loop_exit hg'),
            ⟨by simp [t1, hI.r110]; exact hI.jL, by simp [t1, hI.r110]; exact hI.all,
              Or.inr (by simp [t1, hI.r110]; rw [hf] at hc; exact hc)⟩, ?_⟩
          simp only [Expr.size]
          omega
    · -- all blocks scanned
      have hjL' : j = L := by have := hI.jL; omega
      have hg1 : (Expr.bin .lt (.reg 110) (.reg 111)).eval w st = some 0 := by
        simp [Expr.eval, BinOp.eval, hI.r110, hI.r111, hjL]
      set t1 : State := { st with regs := Function.update st.regs 115 0 } with ht1
      have q1 : Run w p (.assign 115 (.const 0)) st ω t1 2 := by
        simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 115) (ω := ω) (st := st)
          (e := .const 0) (v := 0) (by simp [Expr.eval, pow_pos])
      have hg' : (Expr.reg 115).eval w t1 = some 0 := by simp [Expr.eval, t1]
      have qb : Run w p kBody st ω t1 _ := Run.cond hg1 q1
      refine ⟨t1, _, Run.loop_iter hg one_ne_zero qb (Run.loop_exit hg'),
        ⟨by simp [t1, hI.r110]; exact hI.jL, by simp [t1, hI.r110]; exact hI.all,
          Or.inl (by simp [t1, hI.r110]; exact hjL')⟩, ?_⟩
      simp only [Expr.size]
      omega

/-- The registers the scan writes. -/
def KW (r : ℕ) : Prop := r = 64 ∨ (110 ≤ r ∧ r ≤ 115)

lemma kStarProg_ok : OK KW (fun _ => False) kStarProg := by
  simp [OK, kStarProg, kLoop, kBody, KW]

lemma kStarProg_noFlip : ScaleChain.NoFlip kStarProg := by
  simp [ScaleChain.NoFlip, kStarProg, kLoop, kBody]

/-- **The scan program.** It halts, writes the scan result into register `64`, and changes no
memory, no real memory, no stream position and no register outside `KW`. -/
theorem kStarProg_run (hw : 1 ≤ w) {ω : ℕ → Bool} {M : ℕ → ℕ} {A m L n1 : ℕ}
    (hb : A + L * m + m + 1 < 2 ^ w) (hLw : L + 1 < 2 ^ w) {st : State}
    (h111 : st.regs 111 = L) (h112 : st.regs 112 = n1) (h86 : st.regs 86 = A)
    (h77 : st.regs 77 = m) (hmem : st.mem = M) :
    ∃ st' c, Run w p kStarProg st ω st' c ∧ KRes M A m L n1 (st'.regs 64) ∧
      st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos ∧
      (∀ r, ¬ KW r → st'.regs r = st.regs r) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h0 : 0 < 2 ^ w := by positivity
  set t1 : State := { st with regs := Function.update st.regs 110 0 } with ht1
  set t2 : State := { t1 with regs := Function.update t1.regs 113 0 } with ht2
  set t3 : State := { t2 with regs := Function.update t2.regs 114 0 } with ht3
  set t4 : State := { t3 with regs := Function.update t3.regs 115 1 } with ht4
  have q1 : Run w p (.assign 110 (.const 0)) st ω t1 _ := Run.assign (by simp [Expr.eval, h0])
  have q2 : Run w p (.assign 113 (.const 0)) t1 ω t2 _ := Run.assign (by simp [Expr.eval, h0])
  have q3 : Run w p (.assign 114 (.const 0)) t2 ω t3 _ := Run.assign (by simp [Expr.eval, h0])
  have q4 : Run w p (.assign 115 (.const 1)) t3 ω t4 _ := Run.assign (by simp [Expr.eval, h1])
  have hI : KInv M A m L n1 0 0 t4 := by
    refine ⟨by simp [t4, t3, t2, t1], by simp [t4, t3, t2, t1, h111], by simp [t4, t3, t2, t1, h112],
      by simp [t4, t3, t2], by simp [t4, t3, cntR], by simp [t4], by simp [t4, t3, t2, t1, h86],
      by simp [t4, t3, t2, t1, h77], by simp [t4, t3, t2, t1, hmem], Nat.zero_le _, Nat.zero_le _,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨st5, c5, q5, hres, -⟩ :=
    kLoop_run (p := p) (ω := ω) hw hb hLw _ 0 0 t4 hI le_rfl
  set t6 : State := { st5 with regs := Function.update st5.regs 64 (st5.regs 110) } with ht6
  have q6 : Run w p (.assign 64 (.reg 110)) st5 ω t6 _ := Run.assign (by simp [Expr.eval])
  have hrun : Run w p kStarProg st ω t6 _ :=
    q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q6))))
  obtain ⟨N, hN⟩ := hrun
  have hfr := ok_frame (w := w) (p := p) (ω := ω) N _ _ _ _ _ hN kStarProg_ok
  have hpos := ScaleChain.pos_frame (w := w) (p := p) (ω := ω) N _ _ _ _ _ hN kStarProg_noFlip
  exact ⟨t6, _, ⟨N, hN⟩, by simpa [t6] using hres, hfr.mem, hfr.rmem, hpos, hfr.regs⟩

/-! ### Two inversion lemmas for runs -/

lemma run_seq_inv {s t : Stmt} {st st2 : State} {ω : ℕ → Bool} {c : ℕ}
    (h : Run w p (.seq s t) st ω st2 c) :
    ∃ st1 c1 c2, Run w p s st ω st1 c1 ∧ Run w p t st1 ω st2 c2 := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => simp [exec] at hn
  | succ n =>
    rw [exec_seq_eq] at hn
    rcases h1 : exec w p ω n s st with _ | ⟨o, st1, c1⟩
    · rw [h1] at hn; simp at hn
    · rw [h1] at hn
      cases o with
      | returned v => simp at hn
      | normal =>
        simp only at hn
        rcases h2 : exec w p ω n t st1 with _ | ⟨o2, st2', c2⟩
        · rw [h2] at hn; simp at hn
        · rw [h2] at hn
          simp only [Option.some.injEq, Prod.mk.injEq] at hn
          obtain ⟨rfl, rfl, rfl⟩ := hn
          exact ⟨st1, c1, c2, ⟨n, h1⟩, ⟨n, h2⟩⟩

lemma run_cond_inv {e : Expr} {s t : Stmt} {st st' : State} {ω : ℕ → Bool} {c v : ℕ}
    (he : e.eval w st = some v) (h : Run w p (.cond e s t) st ω st' c) :
    ∃ c', Run w p (if v = 0 then t else s) st ω st' c' := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => simp [exec] at hn
  | succ n =>
    rw [exec_cond_eq, he] at hn
    simp only at hn
    rcases h1 : exec w p ω n (if v = 0 then t else s) st with _ | ⟨o, st1, c1⟩
    · rw [h1] at hn; simp at hn
    · rw [h1] at hn
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, -⟩ := hn
      exact ⟨c1, ⟨n, h1⟩⟩

/-- A run of a statement that reads no bit does not depend on the bits. -/
lemma run_bits_indep {s : Stmt} {st st' : State} {ω ω' : ℕ → Bool} {c : ℕ}
    (hs : ScaleChain.NoFlip s) (h : Run w p s st ω st' c) : Run w p s st ω' st' c := by
  obtain ⟨n, hn⟩ := h
  have hpos := ScaleChain.pos_frame (w := w) (p := p) (ω := ω) n _ _ _ _ _ hn hs
  exact ⟨n, (exec_window ω n s st _ st' c hn).2 ω' (fun i h1 h2 => by omega)⟩

/-! ### The branch: scan, then the tail or the stored tree -/

/-- **After the forests**: the completed-prefix scan, then the tail (`r64 ≠ 0`) or nothing (the
stored tree's flags are already in the output region). -/
def branchProg (mo a0 : ℕ) : Stmt := .seq kStarProg (.cond (.reg 64) (tailProg mo a0) .nop)

/-- The flag count of a block is the size of its forest. -/
lemma cntR_eq_card {m : ℕ} {M : ℕ → ℕ} {A i : ℕ} {F : Finset (Fin m)}
    (hfl : ∀ g : Fin m, M (A + i * m + g) = 1 ↔ g ∈ F) : cntR M A m i m = F.card := by
  unfold cntR
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_filter, mem_range, mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hx, h1⟩
    exact ⟨⟨x, hx⟩, (hfl ⟨x, hx⟩).1 h1, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.isLt, (hfl g).2 hg⟩

variable {n m mo : ℕ} [Nonempty (Fin n)] {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

/-- **Exact law of everything after the forests.** From a memory holding the flags of a reachable
forest state `s` (as `EncU` stores them), the inputs of `tailProg`, and the stored tree's flags in the
output region, `branchProg` returns a tree distributed **exactly** as `condTree s`: the conditional
law of the faithful Section 6 procedure's returned tree given the forest state. -/
theorem branchProg_law (hw : 1 ≤ w) (G : Multigraph (Fin n) (Fin m)) (L : ℕ)
    {WS PR CAP RO TR A B : ℕ} (a0 : Fin mo) (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair) {s : PState (Fin m)} (hR : Reach G s) (hI : ForestInv G s)
    (T₀ : Finset (Fin mo)) {st0 : State}
    (hflags : ∀ j < L, ∀ g : Fin m, st0.mem (A + j * m + g) = 1 ↔ g ∈ s.acc j)
    (h111 : st0.regs 111 = L) (h112 : st0.regs 112 = n - 1)
    (hrin : RIn m mo WS PR CAP RO pair c st0) (h65 : st0.regs 65 = B) (h82 : st0.regs 82 = TR)
    (h86 : st0.regs 86 = A) (hT₀ : outTree mo TR st0 = T₀)
    (hb : A + L * m + m + 1 < 2 ^ w) (hLw : L + 1 < 2 ^ w)
    (hLB : L ≤ 2 ^ B) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A + L * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w) (T : Finset (Fin mo)) :
    coins (ProgOut w p (branchProg mo a0) st0 (outTree mo TR) T) =
      condTree G L hc hsurj T₀ s T := by
  -- the scan, at a fixed bit sequence (it reads none)
  obtain ⟨st1, c1, q1, hres, hmem1, hrmem1, hpos1, hreg1⟩ :=
    kStarProg_run (p := p) (ω := fun _ => false) (M := st0.mem) hw hb hLw h111 h112 h86
      hrin.r77 rfl
  have q1' : ∀ ω, Run w p kStarProg st0 ω st1 c1 := fun ω => run_bits_indep kStarProg_noFlip q1
  -- the scan computes kStar
  have hcard : Fintype.card (Fin n) - 1 = n - 1 := by simp
  obtain ⟨hjL, hall, hstop⟩ := hres
  have hk : kStar G L s = st1.regs 64 := by
    refine kStar_eq_of_scan hR hI hjL (fun i hi => ?_) ?_
    · rw [← cntR_eq_card (hflags i (by omega)), hall i hi, hcard]
    · rcases hstop with h | h
      · exact Or.inl h
      · by_cases hjL' : st1.regs 64 = L
        · exact Or.inl hjL'
        · have hjlt : st1.regs 64 < L := lt_of_le_of_ne hjL hjL'
          right
          rw [← cntR_eq_card (hflags _ hjlt), hcard]
          exact h
  -- the set of good bit sequences, after the scan
  have hset : ProgOut w p (branchProg mo a0) st0 (outTree mo TR) T =
      ProgOut w p (.cond (.reg 64) (tailProg mo a0) .nop) st1 (outTree mo TR) T := by
    ext ω
    simp only [ProgOut, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨st', c', hr, hout⟩
      obtain ⟨st1', c1', c2', hr1, hr2⟩ := run_seq_inv hr
      obtain ⟨rfl, -⟩ := Run.unique hr1 (q1' ω)
      exact ⟨st', c2', hr2, hout⟩
    · rintro ⟨st', c', hr, hout⟩
      exact ⟨st', _, (q1' ω).seq hr, hout⟩
  rw [hset]
  have hg : (Expr.reg 64).eval w st1 = some (st1.regs 64) := by simp [Expr.eval]
  by_cases hk0 : 0 < kStar G L s
  · -- the tail
    have hset2 : ProgOut w p (.cond (.reg 64) (tailProg mo a0) .nop) st1 (outTree mo TR) T =
        ProgOut w p (tailProg mo a0) st1 (outTree mo TR) T := by
      have hne : st1.regs 64 ≠ 0 := by omega
      ext ω
      simp only [ProgOut, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨st', c', hr, hout⟩
        obtain ⟨c'', hr'⟩ := run_cond_inv hg hr
        simp only [hne, ↓reduceIte] at hr'
        exact ⟨st', c'', hr', hout⟩
      · rintro ⟨st', c', hr, hout⟩
        exact ⟨st', _, Run.cond hg (by simpa [hne] using hr), hout⟩
    rw [hset2]
    have hkL : st1.regs 64 ≤ L := hjL
    have hKW : ∀ r, ¬ (r = 64 ∨ (110 ≤ r ∧ r ≤ 115)) → st1.regs r = st0.regs r := hreg1
    have hin : TIn m mo WS PR CAP RO TR A (st1.regs 64) B pair c s st1 := by
      refine ⟨⟨(hKW 77 (by omega)).trans hrin.r77, (hKW 76 (by omega)).trans hrin.r76,
        (hKW 21 (by omega)).trans hrin.r21, (hKW 22 (by omega)).trans hrin.r22,
        (hKW 73 (by omega)).trans hrin.r73, (hKW 75 (by omega)).trans hrin.r75,
        fun k hk => by rw [hmem1]; exact hrin.prs k hk,
        fun k hk => by rw [hrmem1]; exact hrin.caps k hk⟩, rfl,
        (hKW 65 (by omega)).trans h65, (hKW 82 (by omega)).trans h82,
        (hKW 86 (by omega)).trans h86, fun j hj g => by rw [hmem1]; exact hflags j (by omega) g⟩
    have hAk : A + st1.regs 64 * m ≤ RO := by
      have := Nat.mul_le_mul_right m hkL; omega
    rw [tailProg_law hw a0 hc hsurj (by omega) (by omega) hB1 hBw hWS hPR hCAP hAk hRO hTR hin T]
    unfold condTree
    split_ifs
    rw [hk]
    unfold tailTreePMF
    congr!
  · -- the stored tree
    have hk0' : st1.regs 64 = 0 := by omega
    have hset2 : ProgOut w p (.cond (.reg 64) (tailProg mo a0) .nop) st1 (outTree mo TR) T =
        if T₀ = T then Set.univ else ∅ := by
      ext ω
      simp only [ProgOut, Set.mem_ofPred_eq]
      have hout1 : outTree mo TR st1 = T₀ := by
        rw [← hT₀]; simp [outTree, hmem1]
      constructor
      · rintro ⟨st', c', hr, hout⟩
        obtain ⟨c'', hr'⟩ := run_cond_inv hg hr
        simp only [hk0', ↓reduceIte] at hr'
        obtain ⟨N, hN⟩ := hr'
        cases N with
        | zero => simp [exec] at hN
        | succ N =>
          simp [exec] at hN
          obtain ⟨rfl, -⟩ := hN
          rw [hout1] at hout
          simp [hout]
      · intro hω
        split_ifs at hω with hT
        · have hnop : Run w p .nop st1 ω st1 1 := ⟨1, by simp [exec]⟩
          exact ⟨st1, _, Run.cond hg (by simpa [hk0'] using hnop), hout1.trans hT⟩
        · exact absurd hω (Set.notMem_empty _)
    rw [hset2]
    simp only [condTree, hk0, ↓reduceIte]
    split_ifs with hT
    · subst hT; simp
    · simp [PMF.pure_apply, Ne.symm hT]

end Machine

end

end ExactMinCut.Section06.BaseFull

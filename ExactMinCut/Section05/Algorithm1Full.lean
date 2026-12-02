import Mathlib
import ExactMinCut.Section05.Algorithm1Prep

/-!
# Algorithm 1 on the machine from the graph and the tree alone

Paper reference: §5.5, Algorithm 1.

Chains the preparation program `prep` (`Section05/Algorithm1Prep.lean`, which computes the depths,
the one-respecting values `A`, the retained value `μ` and the coin parameters of (2)) with
`Alg1.alg1` (`Section05/Algorithm1Program.lean`).

* `alg1Full_correct`: from just the tree's parent array, the edge ends and the capacities,
  `prep; alg1` halts for every bit stream with Algorithm 1's output (shared stream) in real
  register `78`, within `prepCost n m + alg1Cost n m + 1` operations.
* `alg1Full_theorem_5_1`: if `λ > 0` and some minimum cut crosses at most two tree edges, the result
  is `λ` with probability `> 1/10`.
-/

namespace ExactMinCut.Section05.Alg1Full

open Finset Classical ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Section05 ExactMinCut.Section05.Pipeline ExactMinCut.Section05.Selection

noncomputable section

/-! ### (J) Algorithm 1 from the graph and the tree -/

section Final

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {L : Addr}
variable {F0 CB RB a₀ w₀ w : ℕ} {p : Program}

/-- `prep`'s result is a start state of `alg1`. -/
lemma pre_of_post (pl : PLay n m L RB w) (hT : (univ : Finset T.TEdge).Nonempty) {S : State}
    (h : PostP G T L RB a₀ (retained G T hT) S) :
    Alg1.Pre G T (retained G T hT) S.rmem a₀ (fun _ => ⟨0, pl.hn⟩)
      (fun v => T.depth v - T.depth T.root) L S := by
  obtain ⟨⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, -⟩, hP, hE, -, hpos⟩,
    hT', h77, -, h4, h5, h6, h7, h8⟩ := h
  exact ⟨⟨h4, h5, h6, h7, h8, rfl, hpos⟩,
    ⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩, hP, hE,
    fun v => (hT' v).1, fun v => by rw [(hT' v).2.1], h77⟩

/-- **Algorithm 1 on the machine, from the graph and the tree.** From a state holding only the
tree's parent array, the edge ends and the capacities, `prep; alg1` halts for every bit stream,
within `prepCost n m + alg1Cost n m + 1` operations, with Algorithm 1's output on the shared
stream (for the coin parameters `R` that `prep` wrote, which are exactly those of (2)) in real
register `78`. -/
theorem alg1Full_correct (hT : (univ : Finset T.TEdge).Nonempty)
    (lay : Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w) {S0 : State}
    (hS0 : PIn G T L RB a₀ S0) :
    ∃ R : ℕ → ℝ, (∀ a : Fin m, xOf R a = (treePathSystem G T).coinNum (retained G T hT) a ∧
        DOf R a = 2 * retained G T hT) ∧
      ∀ ω : ℕ → Bool, ∃ N st' c, exec w p ω N (alg1Full n m L F0 CB RB) S0 =
          some (.normal, st', c) ∧ c ≤ prepCost n m + Alg1.alg1Cost n m + 1 ∧
        st'.rregs 78 = outputVec G T hT (sharedVec (R := R) (a₀ := a₀) (Equiv.refl (Fin m)) ω) := by
  obtain ⟨N1, o1, S, c1, he1, ⟨rfl, hpost⟩, hc1⟩ :=
    prep_triple (p := p) (ω := fun _ => false) (a₀ := a₀) pl hT S0 hS0
  have hpos : S.pos = S0.pos := by rw [hpost.1.2.2.2.2, hS0.2.2.2]
  have hwin := (exec_window (fun _ => false) N1 _ S0 _ S c1 he1).2
  have he : ∀ ω, exec w p ω N1 (prep n m L RB) S0 = some (.normal, S, c1) :=
    fun ω => hwin ω (fun i h1 h2 => by omega)
  have hcoin := hpost.2.2.2.1
  refine ⟨S.rmem, fun a => ⟨?_, ?_⟩, fun ω => ?_⟩
  · rw [xOf, PathSystem.coinNum, (hcoin a).1, two_mul]; rfl
  · rw [DOf, (hcoin a).2, two_mul]
  · obtain ⟨N2, st', c2, he2, hc2, h78⟩ := Alg1.alg1_correct (p := p) hT lay (pre_of_post pl hT hpost)
      (Ar := fun v => G.cutCap (T.sub v)) (fun v => (hpost.2.1 v).2.2) hpost.1.2.2.2.1
      (T.depth T.root) (fun v => Nat.sub_add_cancel (LCA.depth_root_le T v))
      (fun v hv => (A_eq_cutCap G T ⟨v, hv⟩).symm) ω
    have h1 : Triple w p ω (· = S0) (prep n m L RB) (fun o x => o = .normal ∧ x = S) c1 :=
      fun st hst => ⟨N1, .normal, S, c1, by subst hst; exact he ω, ⟨rfl, rfl⟩, le_rfl⟩
    have h2 : Triple w p ω (· = S) (Alg1.alg1 n m L.PB L.OB F0 CB L.EB RB)
        (fun o x => o = .normal ∧ x.rregs 78 =
          outputVec G T hT (sharedVec (R := S.rmem) (a₀ := a₀) (Equiv.refl (Fin m)) ω)) c2 :=
      fun st hst => ⟨N2, .normal, st', c2, by subst hst; exact he2, ⟨rfl, h78⟩, le_rfl⟩
    obtain ⟨N, o, st'', c, hex, ⟨rfl, h⟩, hc⟩ := triple_seq h1 h2 S0 rfl
    exact ⟨N, st'', c, hex, by omega, h⟩

/-- **Theorem 5.1 for the full machine program.** If `λ > 0` and some minimum cut crosses at most
two tree edges, then with probability `> 1/10` the program `prep; alg1`, started from just the
parent array, the edge ends and the capacities, halts with `λ` in real register `78`. -/
theorem alg1Full_theorem_5_1 (hT : (univ : Finset T.TEdge).Nonempty) (hpos : 0 < G.minCut)
    {C : Finset (Fin n)} (hC : G.IsMinCut C) (hB : (treeBoundary T C).card ≤ 2)
    (lay : Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w) {S0 : State}
    (hS0 : PIn G T L RB a₀ S0) :
    ENNReal.ofReal (1 / 10) < coins {ω | ∃ N st' c,
      exec w p ω N (alg1Full n m L F0 CB RB) S0 = some (.normal, st', c) ∧
        st'.rregs 78 = G.minCut} := by
  obtain ⟨R, hR, hrun⟩ := alg1Full_correct (p := p) hT lay pl hS0
  refine lt_of_lt_of_le (theorem_5_1_shared (R := R) (a₀ := a₀) hT hpos hC hB
    (Equiv.refl (Fin m)) hR) (MeasureTheory.measure_mono fun ω hω => ?_)
  obtain ⟨N, st', c, he, -, h78⟩ := hrun ω
  exact ⟨N, st', c, he, h78.trans hω⟩

end Final

end

end ExactMinCut.Section05.Alg1Full

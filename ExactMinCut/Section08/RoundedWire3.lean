import Mathlib
import ExactMinCut.Section08.RoundedWire2
import ExactMinCut.Section08.AggDeadline

/-!
# The rounded call's inputs from the aggregated history: what the earlier stages must write

Paper reference: §7 (Lemma 7.1: the maximum spanning tree of the pair priorities; Lemma 7.2: each
original edge's path-minimum tree pair `f(a)`), §8.2 (the per-edge deadlines `L/τ_e`, the Poisson
masses `c_a A_a`).

`RoundedWire2.callProg_faithful` needs, for a fixed aggregated history `ω` (pair priorities and
capacity-proportional representatives), the hypotheses `InstR` (the registers encode the deadlines
`A = aggA ω` and the tree times `τ = aggTimes ω` with a common factor `κ₀`), the spanning initial tree
and the generator masses `y_j/d_j = c_j A_j` (`0` for loops). This file reduces them to concrete,
**division-free** array contents (`WireSpec`), with `κ₀ = 2D/L`, `L = 1024K`:

* the initial-tree list `tl` enumerates (without repetition) the representatives of the tree pairs
  (`aggTr`);
* `kap t = κ_f = 2^{R_f} c_f` for the tree pair `f` whose representative is `tl t`;
* `d_j = κ_{f(j)}` for every non-loop edge `j`, where `f(j)` is the path-minimum tree pair of `j`'s
  pair (Lemma 7.2, `pathMinSel`); for a loop `d_j = L / A_j`;
* `y_j = L c_j` for every non-loop edge, `0` for a loop.

* **`instR_of_wire`**, **`hmm_of_wire`**, **`hspan_of_wire`**: these contents give `InstR`, the mass
  condition and the spanning condition (the last for a connected graph).
* **`callProg_faithful_wire`**: `callProg_faithful` with these hypotheses in place of `InstR`, the
  masses and the spanning condition: the machine call's output partition (before the bit-budget
  event) has exactly the faithful aggregated step's law for the history `ω`.

What this file does **not** provide is a machine program writing these arrays (the aggregation,
the pair priorities, the maximum spanning tree of the pairs and the path minima `κ_{f(j)}`).
-/

namespace ExactMinCut.Section08.RoundedWire

open MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section08.RoundedCall
  ExactMinCut.AggStep ExactMinCut.Section09 ExactMinCut.StopMain ExactMinCut.OrderMain
  ExactMinCut.Bridge82 ExactMinCut.AggDeadline ExactMinCut.Section10.AlgStepFinal
  Classical Finset
open scoped ENNReal NNReal

noncomputable section

variable {n m : ℕ} [NeZero m]

/-- Connectivity by `S` from connectivity by all edges, when `S` joins the ends of every edge. -/
lemma joined_of_ends {G : Multigraph (Fin n) (Fin m)} {S : Finset (Fin m)}
    (hS : ∀ a, G.Joined S (G.ends a).1 (G.ends a).2) {u v : Fin n}
    (h : G.Joined univ u v) : G.Joined S u v := by
  induction h with
  | refl => exact joined_refl G _ _
  | tail _ hab ih =>
    obtain ⟨g, -, h1 | h1⟩ := hab
    · have h2 := hS g; rw [h1] at h2; exact joined_trans G ih h2
    · have h2 := hS g; rw [h1] at h2; exact joined_trans G ih (joined_symm G h2)

/-- **The array contents the earlier stages must write** for the aggregated history `ω`
(`L = 1024K`; `pw f = 2^{R_f} c_f` the pair priority of Lemma 7.1). -/
structure WireSpec (G : Multigraph (Fin n) (Fin m)) (K : ℕ) (ids : List (Pairs G))
    (ω : (Pairs G → ℕ) × (Pairs G → NL G)) (ι : Pairs G → ℕ) (T : ℕ) (tl : ℕ → ℕ)
    (y d kap : ℕ → ℝ) : Prop where
  htl : ∀ t < T, tl t < m
  hinj : ∀ t < T, ∀ t' < T, tl t = tl t' → t = t'
  hTr : RoundedLink.TrOf T tl = aggTr G K ids ω
  hkap : ∀ t < T, ∃ f ∈ aggTree G K ids ω, (ω.2 f).1 = fm m (tl t) ∧
    kap t = Section07.priorityWeight (pairG G).cap ω.1 f
  hd : ∀ j < m, ∀ ha : (G.ends (fm m j)).1 ≠ (G.ends (fm m j)).2, ∃ f,
    pathMinSel (pairG G) (Section07.priorityWeight (pairG G).cap ω.1) ι (aggTree G K ids ω)
      (prA G ⟨fm m j, ha⟩) = some f ∧ d j = Section07.priorityWeight (pairG G).cap ω.1 f
  hdl : ∀ j < m, (G.ends (fm m j)).1 = (G.ends (fm m j)).2 →
    d j = 1024 * K / aggA G K ids ω (fm m j)
  hy : ∀ j, y j = if (G.ends (fm m j)).1 = (G.ends (fm m j)).2 then 0
    else 1024 * K * G.cap (fm m j)

variable {G : Multigraph (Fin n) (Fin m)} {K : ℕ} {ids : List (Pairs G)}
  {ω : (Pairs G → ℕ) × (Pairs G → NL G)} {ι : Pairs G → ℕ} {T : ℕ} {tl : ℕ → ℕ}
  {y d kap : ℕ → ℝ}

/-- `d_j = L / A_j` for every edge. -/
lemma d_eq_of_wire (hpos : ∀ a, 0 < G.cap a) (hK : 1 ≤ K) (hids : ∀ f, f ∈ ids)
    (hf : ∀ f, prA G (ω.2 f) = f) (hW : WireSpec G K ids ω ι T tl y d kap) {j : ℕ}
    (hj : j < m) : d j = 1024 * K / aggA G K ids ω (fm m j) := by
  by_cases ha : (G.ends (fm m j)).1 = (G.ends (fm m j)).2
  · exact hW.hdl j hj ha
  · obtain ⟨f, hsel, hdj⟩ := hW.hd j hj ha
    have := (aggA_eq_pathMin hpos K hids ω hf ι (fm m j) ha hsel).1
    have hpw : 0 < Section07.priorityWeight (pairG G).cap ω.1 f := by
      unfold Section07.priorityWeight; have := pairCap_pos hpos f; positivity
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    rw [this, hdj]
    field_simp

/-- `kap_t = L / τ_{tl t}` for every listed tree edge. -/
lemma kap_eq_of_wire (hf : ∀ f, prA G (ω.2 f) = f) (hW : WireSpec G K ids ω ι T tl y d kap)
    (hpos : ∀ a, 0 < G.cap a) (hK : 1 ≤ K) {t : ℕ} (ht : t < T) :
    kap t = 1024 * K / aggTimes G K ω (fm m (tl t)) := by
  obtain ⟨f, -, hrep, hk⟩ := hW.hkap t ht
  rw [← hrep, aggTimes_rep K ω f (hf f), hk]
  unfold timesU Section07.priorityWeight
  have := pairCap_pos hpos f
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  field_simp

/-- **`InstR` from the array contents**, with `κ₀ = 2D/L`. -/
theorem instR_of_wire (hpos : ∀ a, 0 < G.cap a) (hK : 1 ≤ K) (hids : ∀ f, f ∈ ids)
    (hf : ∀ f, prA G (ω.2 f) = f) {D : ℕ} (hD : 0 < D) (hW : WireSpec G K ids ω ι T tl y d kap) :
    RoundedLink.InstR (aggA G K ids ω) (aggTimes G K ω) D T tl d kap (2 * D / (1024 * K)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨hD, aggA_pos hK hpos ids ω, fun j hj => ?_, hW.htl, hW.hinj,
    fun t _ => aggTimes_pos hK hpos ω _, fun t ht => ?_⟩
  · rw [d_eq_of_wire hpos hK hids hf hW hj]
    have := aggA_pos hK hpos ids ω (fm m j)
    field_simp
  · rw [kap_eq_of_wire hf hW hpos hK ht]
    have := aggTimes_pos hK hpos ω (fm m (tl t))
    field_simp

/-- **The generator masses from the array contents**: `y_j/d_j = c_j A_j`, `0` on loops. -/
theorem hmm_of_wire (hpos : ∀ a, 0 < G.cap a) (hK : 1 ≤ K) (hids : ∀ f, f ∈ ids)
    (hf : ∀ f, prA G (ω.2 f) = f) (hW : WireSpec G K ids ω ι T tl y d kap) (a : Fin m) :
    (fun j => (y j / d j).toNNReal) (a : ℕ) =
      if a ∈ loops G then 0 else Real.toNNReal (G.cap a * aggA G K ids ω a) := by
  have hfa : fm m (a : ℕ) = a := RoundedLink.fm_val a
  simp only
  rw [hW.hy, hfa]
  by_cases ha : (G.ends a).1 = (G.ends a).2
  · have hl : a ∈ loops G := by simp [loops, ha]
    simp [ha, hl]
  · have hl : a ∉ loops G := by simp [loops, ha]
    simp only [ha, hl, ite_false]
    rw [d_eq_of_wire hpos hK hids hf hW a.2, hfa]
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have := aggA_pos hK hpos ids ω a
    congr 1
    field_simp

/-- **The spanning condition from the array contents** (for a connected graph). -/
theorem hspan_of_wire (hconn : ∀ u v, G.Joined univ u v) (hids : ∀ f, f ∈ ids)
    (hf : ∀ f, prA G (ω.2 f) = f) (hW : WireSpec G K ids ω ι T tl y d kap) :
    ∀ u v, G.Joined (RoundedLink.TrOf T tl) u v := by
  intro u v
  rw [hW.hTr]
  exact joined_of_ends (aggTr_joined hids ω hf) (hconn u v)

/-- **The machine call's output partition has the faithful aggregated step's law** for the
history `ω`, given the array contents `WireSpec` (and the paper's `qcap`/`qc` relation): the
law of `jR G (selF L I)` under `L ∼ genLaw(y/d)`, `I ∼ unif` is the faithful expectation, with
deadlines `aggA ω` and tree times `aggTimes ω`. With `callProg_law` this is the machine's output
law up to `P[Bad]`. -/
theorem callProg_faithful_wire [Nonempty (Fin n)] (D : ℕ) [NeZero D] (qcap : ℕ) (qc : ℝ)
    (hK : 1 ≤ K) (hq : ∀ k : ℕ, ((k : ℝ) - 1 < qc ↔ k ≤ qcap)) (hq1 : 1 ≤ qcap)
    (hpos : ∀ a, 0 < G.cap a) (hconn : ∀ u v, G.Joined univ u v) (hids : ∀ f, f ∈ ids)
    (hf : ∀ f, prA G (ω.2 f) = f) (hW : WireSpec G K ids ω ι T tl y d kap)
    (Rel : Finset (Fin n × Fin n)) :
    ((selLaw (fun j => (y j / d j).toNNReal) D m K (by omega)).map
        (fun x => jR G (selF G K qcap D T x.1 tl d kap x.2))) Rel =
      ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i : Fin K,
          (if jR G (forest G i (selListAllO RoundedLink.ordI RoundedLink.lstS RoundedLink.lstS G K
            qc (RoundedLink.ΓOf (aggA G K ids ω) D) (RoundedLink.TrOf T tl) (aggTimes G K ω)
            (Bridge82.embP (aggA G K ids ω) D (dropRows (loops G) c)))) = Rel then (1 : ℝ≥0∞)
            else 0)
        ∂(TZero.lowLaw (Bridge82.paperMean G.cap (aggA G K ids ω) D)) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  exact callProg_faithful G D K qcap qc hK hq hq1 (by positivity)
    (instR_of_wire hpos hK hids hf hD hW) (hspan_of_wire hconn hids hf hW)
    (fun a => (hpos a).le) (hmm_of_wire hpos hK hids hf hW) Rel

end

end ExactMinCut.Section08.RoundedWire

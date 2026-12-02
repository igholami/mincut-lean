import Mathlib
import ExactMinCut.Section10.DepthProgram

/-!
# The run theorem and the law of the nested depth program

Paper reference: §10 (the recursion over depths).

`DepthProgram.depth_close` is stated for laws of a *bind form*: the depth-`(r+1)` output law is the
level law bound with the lifted depth-`r` law on the quotient instance. This file proves that the
machine's nested program `DepthProgram.depthProg` has exactly that law, and hence that
`depth_close` applies to the actual program.

**(A) Sequential composition over the shared bit stream** (generic, for any statements).
* `runS` is the canonical result of a statement (the halting run, if any).
* `runS_window` / `runS_congr`: a halting run reads exactly a window of bits starting at the
  start position; the result depends only on the bits from the start position on.
* `measurableSet_runS`: every event about the result is measurable (it is a countable union of
  cylinders over the windows read).
* `outMap s st f`: `some (f st')` if `s` halts normally in `st'`, else `none`.
* **`seq_law` (strong Markov property for statements):** the output law of `s; t` is the law of
  (an abstraction of) the final state of `s`, bound with the output law of `t` from that state —
  provided the latter depends only on the abstraction on the states `s` can reach. The proof splits
  the bit space by the window read by `s`; on each window, `s`'s event depends on bits below the end
  of the window and `t`'s output on bits from there on (`lintegral_indicator_indep`).
* `seq_det_left`, `law_det`: deterministic stages.

**(B) The depth law.** Under an explicit stage interface (`DepthHyp`: the base and level laws, the
copy and lift steps are deterministic and correct on the states they are run on),
`depth_law` proves by induction on `s` that the output law of `depthProg s` from any input state
is `depthLaw s` — the bind form of `depth_close`. `depth_machine_close` then concludes the
closeness of the machine's depth-`s` output law to any mathematical law of the same bind form.
`depthProg_run` is the pointwise run statement (all stages halt ⇒ the depth program halts with
the lifted output).

**(C) Frames.** `Preserves R s` (every halting run of `s` relates start and end state by `R`);
it is closed under `seq` and hence under `depthProg` (`preserves_depthProg`). With
`AgreeOn D` (word memory unchanged on the address set `D`) this is the frame discipline: if every
stage at depths `≤ r` writes outside the outer level's data region `D`, the outer data survive the
inner call (`lift_hyp_of_frame` derives the lift hypothesis of `DepthHyp` from a frame and a lift
that is correct on every state agreeing with the copy's output on `D`).

**Not done here (honest list).**
* The `DepthHyp` hypotheses are not yet discharged for the concrete per-depth programs
  (`LevelFull.levelAll`, `DepthProgram.copyProg`, `RecursionProgram.liftProg` with per-depth
  offsets): this needs (i) `levelAll`'s output law in `outMap` form (the reader `levelR` gives it on
  the good event), (ii) concrete disjoint per-depth regions and the corresponding `Preserves`
  facts for each stage, (iii) the per-level inputs (schedule tables, initial trees).
* The base law (Section 6 on the machine) enters as `DepthHyp.base_law`.
-/

namespace ExactMinCut.Section10.DepthRun

open MeasureTheory ExactMinCut.Model ExactMinCut.Section10.RecursionProgram
  ExactMinCut.Section10.DepthProgram
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-! ### (A) Canonical runs and their windows -/

section Run

open Classical in
/-- The canonical result of running `s` from `st` on the bits `ω`: the halting run, if any. -/
def runS (w : ℕ) (p : Program) (s : Stmt) (st : State) (ω : ℕ → Bool) :
    Option (Outcome × State × ℕ) :=
  if h : ∃ n, (exec w p ω n s st).isSome then exec w p ω (Nat.find h) s st else none

lemma runS_of_exec {n : ℕ} {s : Stmt} {st : State} {ω : ℕ → Bool} {r : Outcome × State × ℕ}
    (h : exec w p ω n s st = some r) : runS w p s st ω = some r := by
  have hex : ∃ n, (exec w p ω n s st).isSome := ⟨n, by rw [h]; rfl⟩
  unfold runS
  simp only [hex, ↓reduceDIte]
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  rw [hr', exec_unique hr' h]

lemma exec_of_runS {s : Stmt} {st : State} {ω : ℕ → Bool} {r : Outcome × State × ℕ}
    (h : runS w p s st ω = some r) : ∃ n, exec w p ω n s st = some r := by
  unfold runS at h
  by_cases hex : ∃ n, (exec w p ω n s st).isSome
  · simp only [hex, ↓reduceDIte] at h; exact ⟨_, h⟩
  · simp only [hex, ↓reduceDIte] at h; exact absurd h (by simp)

/-- **Window.** A halting run reads exactly the bits in `[st.pos, st'.pos)`. -/
lemma runS_window {s : Stmt} {st : State} {ω : ℕ → Bool} {o : Outcome} {st' : State} {c : ℕ}
    (h : runS w p s st ω = some (o, st', c)) :
    st.pos ≤ st'.pos ∧ ∀ ω' : ℕ → Bool, (∀ i, st.pos ≤ i → i < st'.pos → ω' i = ω i) →
      runS w p s st ω' = some (o, st', c) := by
  obtain ⟨n, hn⟩ := exec_of_runS h
  obtain ⟨h1, h2⟩ := exec_window ω n s st o st' c hn
  exact ⟨h1, fun ω' hω' => runS_of_exec (h2 ω' hω')⟩

/-- The result depends only on the bits from the start position on. -/
lemma runS_congr {s : Stmt} {st : State} {ω ω' : ℕ → Bool}
    (h : ∀ i, st.pos ≤ i → ω i = ω' i) : runS w p s st ω = runS w p s st ω' := by
  cases hr : runS w p s st ω with
  | some r =>
    obtain ⟨o, st', c⟩ := r
    exact ((runS_window hr).2 ω' fun i hi _ => (h i hi).symm).symm
  | none =>
    cases hr' : runS w p s st ω' with
    | none => rfl
    | some r =>
      obtain ⟨o, st', c⟩ := r
      have := (runS_window hr').2 ω fun i hi _ => h i hi
      rw [hr] at this
      exact absurd this (by simp)

/-- Sequencing after a normal halt. -/
lemma runS_seq_normal {s t : Stmt} {st : State} {ω : ℕ → Bool} {st1 : State} {c : ℕ}
    (h : runS w p s st ω = some (.normal, st1, c)) :
    runS w p (.seq s t) st ω = (runS w p t st1 ω).map fun r => (r.1, r.2.1, c + r.2.2 + 1) := by
  obtain ⟨n, hn⟩ := exec_of_runS h
  cases ht : runS w p t st1 ω with
  | some r =>
    obtain ⟨o, st2, c'⟩ := r
    obtain ⟨m, hm⟩ := exec_of_runS ht
    have := exec_seq_normal (t := t) (exec_mono (le_max_left n m) hn)
      (exec_mono (le_max_right n m) hm)
    simpa using runS_of_exec this
  | none =>
    simp only [Option.map_none]
    by_contra hne
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨k, hk⟩ := exec_of_runS hr
    cases k with
    | zero => simp [exec] at hk
    | succ k =>
      rw [exec_seq_eq] at hk
      cases hs : exec w p ω k s st with
      | none => simp [hs] at hk
      | some r1 =>
        obtain ⟨o1, st1', c1⟩ := r1
        have hs' : exec w p ω k s st = some (.normal, st1, c) := by rw [hs, exec_unique hs hn]
        rw [hs'] at hk
        cases ht2 : exec w p ω k t st1 with
        | none => simp [ht2] at hk
        | some r2 => rw [runS_of_exec ht2] at ht; exact absurd ht (by simp)

/-- If `s` does not halt normally, neither does `s; t`. -/
lemma runS_seq_not_normal {s t : Stmt} {st : State} {ω : ℕ → Bool}
    (h : ∀ st1 c, runS w p s st ω ≠ some (.normal, st1, c)) (st2 : State) (c2 : ℕ) :
    runS w p (.seq s t) st ω ≠ some (.normal, st2, c2) := by
  intro hr
  obtain ⟨k, hk⟩ := exec_of_runS hr
  cases k with
  | zero => simp [exec] at hk
  | succ k =>
    rw [exec_seq_eq] at hk
    cases hs : exec w p ω k s st with
    | none => simp [hs] at hk
    | some r1 =>
      obtain ⟨o1, st1, c1⟩ := r1
      cases o1 with
      | returned v => simp [hs] at hk
      | normal => exact h st1 c1 (runS_of_exec hs)

end Run

/-! ### Output maps -/

section Out

/-- The output of `s` from `st`: `some (f st')` if `s` halts normally in `st'`, else `none`. -/
def outMap (w : ℕ) (p : Program) (s : Stmt) (st : State) {β : Type} (f : State → β)
    (ω : ℕ → Bool) : Option β :=
  match runS w p s st ω with
  | some (.normal, st', _) => some (f st')
  | _ => none

variable {β : Type}

lemma outMap_of_normal {s : Stmt} {st : State} {f : State → β} {ω : ℕ → Bool} {st' : State}
    {c : ℕ} (h : runS w p s st ω = some (.normal, st', c)) : outMap w p s st f ω = some (f st') := by
  unfold outMap; rw [h]

lemma outMap_of_not_normal {s : Stmt} {st : State} {f : State → β} {ω : ℕ → Bool}
    (h : ∀ st' c, runS w p s st ω ≠ some (.normal, st', c)) : outMap w p s st f ω = none := by
  unfold outMap
  rcases hr : runS w p s st ω with _ | ⟨_ | v, st', c⟩
  · rfl
  · exact absurd hr (h st' c)
  · rfl

/-- The output of `s; t`, in terms of the run of `s`. -/
lemma outMap_seq (s t : Stmt) (st : State) (f : State → β) (ω : ℕ → Bool) :
    outMap w p (.seq s t) st f ω =
      match runS w p s st ω with
      | some (.normal, st1, _) => outMap w p t st1 f ω
      | _ => none := by
  rcases hs : runS w p s st ω with _ | ⟨_ | v, st1, c⟩
  · exact outMap_of_not_normal (runS_seq_not_normal (fun st1 c h => by rw [hs] at h; cases h))
  · show outMap w p (.seq s t) st f ω = outMap w p t st1 f ω
    have hseq := runS_seq_normal (t := t) hs
    unfold outMap
    rw [hseq]
    rcases runS w p t st1 ω with _ | ⟨_ | v', st2, c2⟩ <;> rfl
  · exact outMap_of_not_normal (runS_seq_not_normal (fun st1 c h => by rw [hs] at h; cases h))

/-- The output depends only on the bits from the start position on. -/
lemma outMap_congr {s : Stmt} {st : State} {f : State → β} {ω ω' : ℕ → Bool}
    (h : ∀ i, st.pos ≤ i → ω i = ω' i) : outMap w p s st f ω = outMap w p s st f ω' := by
  unfold outMap; rw [runS_congr h]

end Out

/-! ### Measurability via windows -/

section Meas

/-- The bit sequence equal to `l` on `[a, a + |l|)` and `false` elsewhere. -/
def extL (a : ℕ) (l : List Bool) : ℕ → Bool := fun i =>
  if h : a ≤ i ∧ i - a < l.length then l[i - a] else false

lemma extL_mem (a : ℕ) (l : List Bool) : extL a l ∈ cylL a l := by
  intro i hi
  simp [extL, hi]

/-- `l` is a *halting window* of `s` from `st`: the run on `extL st.pos l` halts after reading
exactly `l`. -/
def Good (w : ℕ) (p : Program) (s : Stmt) (st : State) (l : List Bool) : Prop :=
  ∃ r, runS w p s st (extL st.pos l) = some r ∧ r.2.1.pos = st.pos + l.length

lemma runS_of_cyl {s : Stmt} {st : State} {l : List Bool} (hl : Good w p s st l)
    {ω : ℕ → Bool} (hω : ω ∈ cylL st.pos l) :
    runS w p s st ω = runS w p s st (extL st.pos l) := by
  obtain ⟨⟨o, st', c⟩, hr, hpos⟩ := hl
  rw [hr]
  refine (runS_window hr).2 ω fun i hi1 hi2 => ?_
  have hi : i - st.pos < l.length := by simp only at hpos; omega
  have := hω (i - st.pos) hi
  rw [show st.pos + (i - st.pos) = i by omega] at this
  rw [this]
  simp [extL, hi1, hi]

lemma good_of_runS {s : Stmt} {st : State} {ω : ℕ → Bool} {r : Outcome × State × ℕ}
    (h : runS w p s st ω = some r) :
    Good w p s st (window ω st.pos (r.2.1.pos - st.pos)) ∧
      ω ∈ cylL st.pos (window ω st.pos (r.2.1.pos - st.pos)) := by
  obtain ⟨o, st', c⟩ := r
  have hle := (runS_window h).1
  refine ⟨⟨(o, st', c), ?_, ?_⟩, mem_cylL_window ω _ _⟩
  · refine (runS_window h).2 _ fun i hi1 hi2 => ?_
    have hi : i - st.pos < (window ω st.pos (st'.pos - st.pos)).length := by
      simp [window]; omega
    simp only [extL, hi1, hi, and_self, dite_true]
    simp [window, show st.pos + (i - st.pos) = i by omega]
  · simp [window]; omega

lemma good_unique {s : Stmt} {st : State} {l l' : List Bool} (hl : Good w p s st l)
    (hl' : Good w p s st l') {ω : ℕ → Bool} (hω : ω ∈ cylL st.pos l)
    (hω' : ω ∈ cylL st.pos l') : l = l' := by
  have e1 := runS_of_cyl hl hω
  have e2 := runS_of_cyl hl' hω'
  obtain ⟨r, hr, hpos⟩ := hl
  obtain ⟨r', hr', hpos'⟩ := hl'
  have : some r = some r' := by rw [← hr, ← hr', ← e1]; exact e2
  obtain rfl := Option.some.inj this
  have hlen : l.length = l'.length := by omega
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  rw [← hω i h1, ← hω' i h2]

/-- **Every event about the result of a run is measurable.** -/
theorem measurableSet_runS (s : Stmt) (st : State) (Q : Option (Outcome × State × ℕ) → Prop) :
    MeasurableSet {ω | Q (runS w p s st ω)} := by
  classical
  have hcyl : ∀ l, MeasurableSet {ω | Good w p s st l ∧ ω ∈ cylL st.pos l} := fun l => by
    by_cases hl : Good w p s st l
    · simpa [hl] using measurableSet_cylL st.pos l
    · simp [hl]
  have hhalt : {ω | (runS w p s st ω).isSome} = ⋃ l, {ω | Good w p s st l ∧ ω ∈ cylL st.pos l} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
      exact ⟨_, good_of_runS hr⟩
    · rintro ⟨l, hl, hω⟩
      rw [runS_of_cyl hl hω]
      obtain ⟨r, hr, -⟩ := hl
      rw [hr]; rfl
  have hset : {ω | Q (runS w p s st ω)} =
      (⋃ l, {ω | (Good w p s st l ∧ Q (runS w p s st (extL st.pos l))) ∧ ω ∈ cylL st.pos l}) ∪
        {ω | Q none ∧ ¬ (runS w p s st ω).isSome} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    constructor
    · intro hq
      cases hr : runS w p s st ω with
      | none => right; rw [hr] at hq; exact ⟨hq, by simp⟩
      | some r =>
        left
        obtain ⟨hg, hω⟩ := good_of_runS hr
        refine ⟨_, ⟨hg, ?_⟩, hω⟩
        rw [← runS_of_cyl hg hω, hr]; rw [hr] at hq; exact hq
    · rintro (⟨l, ⟨hl, hq⟩, hω⟩ | ⟨hq, hn⟩)
      · rw [runS_of_cyl hl hω]; exact hq
      · cases hr : runS w p s st ω with
        | none => exact hq
        | some r => rw [hr] at hn; exact absurd rfl hn
  rw [hset]
  refine MeasurableSet.union (MeasurableSet.iUnion fun l => ?_) ?_
  · by_cases hl : Good w p s st l ∧ Q (runS w p s st (extL st.pos l))
    · simpa [hl] using measurableSet_cylL st.pos l
    · simp [hl]
  · by_cases hq : Q none
    · have : {ω | Q none ∧ ¬ (runS w p s st ω).isSome} = {ω | (runS w p s st ω).isSome}ᶜ := by
        ext ω; simp [hq]
      rw [this, hhalt]
      exact (MeasurableSet.iUnion hcyl).compl
    · simp [hq]

lemma measurable_outMap {β : Type} (s : Stmt) (st : State) (f : State → β) :
    Measurable (outMap w p s st f) := by
  intro B _
  have : outMap w p s st f ⁻¹' B =
      {ω | (match runS w p s st ω with
        | some (.normal, st', _) => some (f st')
        | _ => none) ∈ B} := rfl
  rw [this]
  exact measurableSet_runS s st (fun r => (match r with
        | some (.normal, st', _) => some (f st')
        | _ => none) ∈ B)

end Meas

/-! ### (A) The sequential composition law -/

section SeqLaw

variable {β γ : Type}

/-- `l` is a window after which `s` halts *normally*. -/
def GoodN (w : ℕ) (p : Program) (s : Stmt) (st : State) (l : List Bool) : Prop :=
  Good w p s st l ∧ ∃ st1 c, runS w p s st (extL st.pos l) = some (.normal, st1, c)

/-- The bit sequences whose run of `s` reads exactly the normal-halting window `l`. -/
def Sn (w : ℕ) (p : Program) (s : Stmt) (st : State) (l : List Bool) : Set (ℕ → Bool) :=
  {ω | GoodN w p s st l ∧ ω ∈ cylL st.pos l}

lemma measurableSet_Sn (s : Stmt) (st : State) (l : List Bool) :
    MeasurableSet (Sn w p s st l) := by
  classical
  by_cases hl : GoodN w p s st l
  · simpa [Sn, hl] using measurableSet_cylL st.pos l
  · simp [Sn, hl]

lemma Sn_disjoint (s : Stmt) (st : State) : Pairwise (Function.onFun Disjoint (Sn w p s st)) := by
  intro l l' hne
  refine Set.disjoint_left.2 fun ω h h' => hne ?_
  exact good_unique h.1.1 h'.1.1 h.2 h'.2

lemma iUnion_Sn (s : Stmt) (st : State) :
    (⋃ l, Sn w p s st l) = {ω | ∃ st1 c, runS w p s st ω = some (.normal, st1, c)} := by
  ext ω
  simp only [Set.mem_iUnion, Sn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨hg, st1, c, hr⟩, hω⟩
    exact ⟨st1, c, by rw [runS_of_cyl hg hω, hr]⟩
  · rintro ⟨st1, c, hr⟩
    obtain ⟨hg, hω⟩ := good_of_runS hr
    exact ⟨_, ⟨hg, st1, c, by rw [← runS_of_cyl hg hω, hr]⟩, hω⟩

/-- **Strong Markov property for statements.** The output law of `s; t` is the law of the
abstraction `a` of the final state of `s`, bound with the output law of `t`, provided the output
law of `t` from every state that `s` can reach normally depends only on its abstraction. -/
theorem seq_law (s t : Stmt) (st : State) (f : State → β) (a : State → γ)
    (κ : γ → Measure (Option β))
    (hκ : ∀ ω st1 c, runS w p s st ω = some (.normal, st1, c) →
      coins.map (outMap w p t st1 f) = κ (a st1)) :
    coins.map (outMap w p (.seq s t) st f) =
      (coins.map (outMap w p s st a)).bind (fun o => o.elim (Measure.dirac none) κ) := by
  classical
  ext B hB
  rw [Measure.map_apply (measurable_outMap _ _ _) hB,
    Measure.bind_apply hB Measurable.of_discrete.aemeasurable,
    lintegral_map Measurable.of_discrete (measurable_outMap _ _ _),
    ← lintegral_indicator_one (measurable_outMap _ _ _ hB)]
  have hHm : MeasurableSet (⋃ l, Sn w p s st l) := MeasurableSet.iUnion (measurableSet_Sn s st)
  rw [← lintegral_add_compl (fun ω => (outMap w p (.seq s t) st f ⁻¹' B).indicator 1 ω) hHm,
    ← lintegral_add_compl (fun ω => ((outMap w p s st a ω).elim (Measure.dirac none) κ) B) hHm,
    lintegral_iUnion (measurableSet_Sn s st) (Sn_disjoint s st),
    lintegral_iUnion (measurableSet_Sn s st) (Sn_disjoint s st)]
  congr 1
  · refine tsum_congr fun l => ?_
    by_cases hl : GoodN w p s st l
    · obtain ⟨st1, c, hr⟩ := hl.2
      have hrun : ∀ ω ∈ Sn w p s st l, runS w p s st ω = some (.normal, st1, c) :=
        fun ω hω => by rw [runS_of_cyl hl.1 hω.2, hr]
      have hpos : st1.pos = st.pos + l.length := by
        obtain ⟨r, hr', hp⟩ := hl.1
        rw [hr] at hr'; cases hr'; exact hp
      have hSm := measurableSet_Sn (w := w) (p := p) s st l
      set g : (ℕ → Bool) → ℝ≥0∞ := (outMap w p t st1 f ⁻¹' B).indicator 1 with hg
      have hgm : Measurable g := measurable_one.indicator (measurable_outMap _ _ _ hB)
      have eL : ∫⁻ ω in Sn w p s st l, (outMap w p (.seq s t) st f ⁻¹' B).indicator 1 ω ∂coins =
          ∫⁻ ω in Sn w p s st l, g ω ∂coins := by
        refine setLIntegral_congr_fun hSm fun ω hω => ?_
        have e : outMap w p (.seq s t) st f ω = outMap w p t st1 f ω := by
          rw [outMap_seq, hrun ω hω]
        simp only [hg, Set.indicator_apply, Set.mem_preimage, e]
      have eR : ∫⁻ ω in Sn w p s st l, ((outMap w p s st a ω).elim (Measure.dirac none) κ) B
          ∂coins = ∫⁻ _ in Sn w p s st l, κ (a st1) B ∂coins := by
        refine setLIntegral_congr_fun hSm fun ω hω => ?_
        simp only [outMap_of_normal (hrun ω hω), Option.elim_some]
      rw [eL, eR, setLIntegral_const, ← lintegral_indicator hSm,
        lintegral_indicator_indep st1.pos hSm ?_ hgm ?_]
      · rw [hg, lintegral_indicator_one (measurable_outMap _ _ _ hB),
          ← Measure.map_apply (measurable_outMap _ _ _) hB, hκ _ st1 c (hr), mul_comm]
      · intro ω ω' hω
        simp only [Sn, Set.mem_ofPred_eq, cylL]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => by rw [← hω _ (by omega)]; exact h2 i hi⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => by rw [hω _ (by omega)]; exact h2 i hi⟩
      · intro ω ω' hω
        simp only [hg, Set.indicator_apply, Set.mem_preimage]
        rw [outMap_congr (fun i hi => hω i hi)]
        rfl
    · have : Sn w p s st l = ∅ := by ext ω; simp [Sn, hl]
      simp [this]
  · refine setLIntegral_congr_fun hHm.compl fun ω hω => ?_
    have hnn : ∀ st1 c, runS w p s st ω ≠ some (.normal, st1, c) := fun st1 c h => by
      rw [Set.mem_compl_iff, iUnion_Sn] at hω; exact hω ⟨st1, c, h⟩
    have h1 : outMap w p (.seq s t) st f ω = none :=
      outMap_of_not_normal (runS_seq_not_normal hnn)
    have h2 : outMap w p s st a ω = none := outMap_of_not_normal hnn
    simp only [Set.indicator_apply, Set.mem_preimage, h1, h2, Option.elim_none,
      Measure.dirac_apply' _ hB, Pi.one_apply]

/-- A deterministic first stage. -/
lemma outMap_seq_det {s t : Stmt} {st : State} {f : State → β} {st' : State} {c : ℕ}
    (h : ∀ ω, runS w p s st ω = some (.normal, st', c)) :
    outMap w p (.seq s t) st f = outMap w p t st' f := by
  funext ω; rw [outMap_seq, h ω]

/-- A deterministic stage has a point-mass output law. -/
lemma law_det {s : Stmt} {st : State} {f : State → β} {st' : State} {c : ℕ}
    (h : ∀ ω, runS w p s st ω = some (.normal, st', c)) :
    coins.map (outMap w p s st f) = Measure.dirac (some (f st')) := by
  have : outMap w p s st f = fun _ => some (f st') := funext fun ω => outMap_of_normal (h ω)
  rw [this, Measure.map_const, measure_univ, one_smul]

end SeqLaw

/-! ### (B) The depth law -/

section Depth

variable {ι β γ : Type}

/-- Failure of the level propagates: the quotient instance and the lift on `Option`. -/
def qO (q : ι → γ → ι) (g : ι) : Option γ → ι := fun o => o.elim g (q g)

/-- The lift on `Option` outputs. -/
def liftO (liftF : ι → γ → β → β) (g : ι) : Option γ → Option β → Option β :=
  fun o => o.elim (fun _ => none) (fun x => Option.map (liftF g x))

/-- The bind-form depth law of `DepthProgram.depth_close`. -/
def depthLaw (ν0 : ι → Measure (Option β)) (lev : ℕ → ι → Measure (Option γ))
    (q : ι → γ → ι) (liftF : ι → γ → β → β) : ℕ → ι → Measure (Option β)
  | 0, g => ν0 g
  | r + 1, g => (lev r g).bind fun o => (depthLaw ν0 lev q liftF r (qO q g o)).map (liftO liftF g o)

lemma depthLaw_succ (ν0 : ι → Measure (Option β)) (lev : ℕ → ι → Measure (Option γ))
    (q : ι → γ → ι) (liftF : ι → γ → β → β) (r : ℕ) (g : ι) :
    depthLaw ν0 lev q liftF (r + 1) g =
      (lev r g).bind fun o => (depthLaw ν0 lev q liftF r (qO q g o)).map (liftO liftF g o) := rfl

/-- **The stage interface of the depth program.** The base and the level have the given output
laws from every input state; the copy step is deterministic and produces an input state of the
inner depth on the quotient instance; the lift is deterministic on every state the inner depth
program can reach, and decodes to the lift of the inner output. -/
structure DepthHyp (w : ℕ) (p : Program) (base : Stmt) (level copy lift : ℕ → Stmt)
    (In : ℕ → ι → State → Prop) (dec : ℕ → ι → State → β) (absL : ℕ → ι → State → γ)
    (q : ι → γ → ι) (liftF : ι → γ → β → β)
    (lev : ℕ → ι → Measure (Option γ)) (ν0 : ι → Measure (Option β)) : Prop where
  base_law : ∀ g st, In 0 g st → coins.map (outMap w p base st (dec 0 g)) = ν0 g
  level_law : ∀ r g st, In (r + 1) g st →
    coins.map (outMap w p (level r) st (absL r g)) = lev r g
  copy_run : ∀ r g st ω st1 c, In (r + 1) g st →
    runS w p (level r) st ω = some (.normal, st1, c) →
    ∃ st2 c2, In r (q g (absL r g st1)) st2 ∧
      ∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2)
  lift_run : ∀ r g st ω st1 c st2 c2, In (r + 1) g st →
    runS w p (level r) st ω = some (.normal, st1, c) →
    (∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2)) →
    ∀ ω' st3 c3, runS w p (DepthProgram.depthProg base level copy lift r) st2 ω' =
      some (.normal, st3, c3) →
      ∃ st4 c4, (∀ ω'', runS w p (lift r) st3 ω'' = some (.normal, st4, c4)) ∧
        dec (r + 1) g st4 = liftF g (absL r g st1) (dec r (q g (absL r g st1)) st3)
  lev_prob : ∀ r g, IsProbabilityMeasure (lev r g)
  base_prob : ∀ g, IsProbabilityMeasure (ν0 g)

variable {base : Stmt} {level copy lift : ℕ → Stmt} {In : ℕ → ι → State → Prop}
  {dec : ℕ → ι → State → β} {absL : ℕ → ι → State → γ} {q : ι → γ → ι}
  {liftF : ι → γ → β → β} {lev : ℕ → ι → Measure (Option γ)} {ν0 : ι → Measure (Option β)}

lemma depthLaw_prob (H : DepthHyp w p base level copy lift In dec absL q liftF lev ν0) :
    ∀ s g, IsProbabilityMeasure (depthLaw ν0 lev q liftF s g) := by
  intro s
  induction s with
  | zero => exact H.base_prob
  | succ r ih =>
    intro g
    have := H.lev_prob r g
    rw [depthLaw_succ]
    refine isProb_bind Measurable.of_discrete fun o => ?_
    have := ih (qO q g o)
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

/-- **The depth law.** From every input state, the output law of the nested machine program
`depthProg s` is the bind-form law `depthLaw s`. -/
theorem depth_law (H : DepthHyp w p base level copy lift In dec absL q liftF lev ν0) (s : ℕ) :
    ∀ g st, In s g st →
      coins.map (outMap w p (DepthProgram.depthProg base level copy lift s) st (dec s g)) =
        depthLaw ν0 lev q liftF s g := by
  induction s with
  | zero => intro g st h; exact H.base_law g st h
  | succ r ih =>
    intro g st hin
    rw [DepthProgram.depthProg_succ,
      seq_law (level r) _ st (dec (r + 1) g) (absL r g)
        (fun x => (depthLaw ν0 lev q liftF r (q g x)).map (Option.map (liftF g x))) ?_,
      H.level_law r g st hin, depthLaw_succ]
    · congr 1
      funext o
      cases o with
      | none =>
        have := depthLaw_prob H r g
        show Measure.dirac none = (depthLaw ν0 lev q liftF r g).map (fun _ => none)
        rw [Measure.map_const, measure_univ, one_smul]
      | some x => rfl
    · intro ω st1 c hlev
      obtain ⟨st2, c2, hin2, hcopy⟩ := H.copy_run r g st ω st1 c hin hlev
      rw [outMap_seq_det hcopy,
        seq_law (DepthProgram.depthProg base level copy lift r) (lift r) st2 (dec (r + 1) g)
          (dec r (q g (absL r g st1)))
          (fun y => Measure.dirac (some (liftF g (absL r g st1) y))) ?_,
        ih _ st2 hin2,
        ← Measure.bind_dirac_eq_map (depthLaw ν0 lev q liftF r (q g (absL r g st1)))
          (Measurable.of_discrete (f := Option.map (liftF g (absL r g st1))))]
      · congr 1
        funext o
        cases o <;> rfl
      · intro ω' st3 c3 hin3
        obtain ⟨st4, c4, hl, hdec⟩ :=
          H.lift_run r g st ω st1 c st2 c2 hin hlev hcopy ω' st3 c3 hin3
        rw [law_det hl, hdec]

/-- **`depth_close` applies to the machine program.** -/
theorem depth_machine_close (H : DepthHyp w p base level copy lift In dec absL q liftF lev ν0)
    (μ : ℕ → ι → Measure (Option β)) (levM : ℕ → ι → Measure (Option γ))
    (hμ : ∀ r g, μ (r + 1) g = (levM r g).bind fun o => (μ r (qO q g o)).map (liftO liftF g o))
    (hlp : ∀ r g, IsProbabilityMeasure (levM r g)) (hμ0 : ∀ g, IsProbabilityMeasure (μ 0 g))
    {ε₀ : ℝ≥0∞} {εl : ℕ → ℝ≥0∞} (h0 : ∀ g, Close (ν0 g) (μ 0 g) ε₀)
    (hl : ∀ r g, Close (lev r g) (levM r g) (εl r)) (s : ℕ) (g : ι) (st : State)
    (hin : In s g st) :
    Close (coins.map (outMap w p (DepthProgram.depthProg base level copy lift s) st (dec s g)))
      (μ s g) (ε₀ + ∑ r ∈ Finset.range s, εl r) := by
  rw [depth_law H s g st hin]
  exact (DepthProgram.depth_close μ (depthLaw ν0 lev q liftF) levM lev (qO q) (liftO liftF)
    (fun _ _ => Measurable.of_discrete) (fun _ _ => Measurable.of_discrete)
    (fun _ _ => Measurable.of_discrete) hμ (fun r g => depthLaw_succ ν0 lev q liftF r g) hlp
    H.lev_prob hμ0 H.base_prob h0 hl s g).2.2

/-- **The run statement.** If the level, the copy, the inner depth program and the lift all halt
normally, the depth program halts normally in the lift's final state. -/
theorem depthProg_run {r : ℕ} {st : State} {ω : ℕ → Bool} {st1 st2 st3 st4 : State}
    {c1 c2 c3 c4 : ℕ}
    (h1 : runS w p (level r) st ω = some (.normal, st1, c1))
    (h2 : runS w p (copy r) st1 ω = some (.normal, st2, c2))
    (h3 : runS w p (DepthProgram.depthProg base level copy lift r) st2 ω =
      some (.normal, st3, c3))
    (h4 : runS w p (lift r) st3 ω = some (.normal, st4, c4)) :
    ∃ c, runS w p (DepthProgram.depthProg base level copy lift (r + 1)) st ω =
      some (.normal, st4, c) := by
  rw [DepthProgram.depthProg_succ, runS_seq_normal h1, runS_seq_normal h2, runS_seq_normal h3, h4]
  exact ⟨_, rfl⟩

end Depth

/-! ### (C) Frames -/

section Frames

/-- Every halting run of `s` relates its start and end states by `R`. -/
def Preserves (w : ℕ) (p : Program) (R : State → State → Prop) (s : Stmt) : Prop :=
  ∀ ω n st o st' c, exec w p ω n s st = some (o, st', c) → R st st'

variable {R : State → State → Prop}

lemma preserves_seq (htrans : ∀ a b c, R a b → R b c → R a c) {s t : Stmt}
    (hs : Preserves w p R s) (ht : Preserves w p R t) : Preserves w p R (.seq s t) := by
  intro ω n st o st' c h
  cases n with
  | zero => simp [exec] at h
  | succ n =>
    rw [exec_seq_eq] at h
    cases h1 : exec w p ω n s st with
    | none => simp [h1] at h
    | some r1 =>
      obtain ⟨o1, st1, c1⟩ := r1
      cases o1 with
      | returned v =>
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact hs ω n st _ st1 c1 h1
      | normal =>
        simp only [h1] at h
        cases h2 : exec w p ω n t st1 with
        | none => simp [h2] at h
        | some r2 =>
          obtain ⟨o2, st2, c2⟩ := r2
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          exact htrans _ _ _ (hs ω n st _ st1 c1 h1) (ht ω n st1 _ st2 c2 h2)

/-- **Frames compose along the depth program.** -/
theorem preserves_depthProg (htrans : ∀ a b c, R a b → R b c → R a c) {base : Stmt}
    {level copy lift : ℕ → Stmt} (hb : Preserves w p R base) (s : ℕ)
    (hl : ∀ r < s, Preserves w p R (level r) ∧ Preserves w p R (copy r) ∧
      Preserves w p R (lift r)) :
    Preserves w p R (DepthProgram.depthProg base level copy lift s) := by
  induction s with
  | zero => exact hb
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := hl r (Nat.lt_succ_self r)
    rw [DepthProgram.depthProg_succ]
    exact preserves_seq htrans h1 (preserves_seq htrans h2
      (preserves_seq htrans (ih fun r' hr' => hl r' (Nat.lt_succ_of_lt hr')) h3))

lemma runS_preserves {s : Stmt} (h : Preserves w p R s) {st : State} {ω : ℕ → Bool}
    {o : Outcome} {st' : State} {c : ℕ} (hr : runS w p s st ω = some (o, st', c)) : R st st' := by
  obtain ⟨n, hn⟩ := exec_of_runS hr
  exact h ω n st o st' c hn

/-- Word memory unchanged on the address set `D` (the outer level's data region). -/
def AgreeOn (D : Set ℕ) (st st' : State) : Prop := ∀ a ∈ D, st'.mem a = st.mem a

lemma agreeOn_trans (D : Set ℕ) : ∀ a b c, AgreeOn D a b → AgreeOn D b c → AgreeOn D a c :=
  fun _ _ _ h1 h2 x hx => (h2 x hx).trans (h1 x hx)

/-- **The lift hypothesis from a frame.** If the inner depth program preserves the outer data
region `D` and the lift is deterministic and correct on every state agreeing with the copy's
output on `D`, then the lift hypothesis of `DepthHyp` holds for this level. -/
theorem lift_hyp_of_frame {β : Type} {base : Stmt} {level copy lift : ℕ → Stmt} {r : ℕ}
    {D : Set ℕ} (hfr : Preserves w p (AgreeOn D) (DepthProgram.depthProg base level copy lift r))
    {st2 : State} {decOut : State → β} {y : State → β}
    (hlift : ∀ st3, AgreeOn D st2 st3 → ∃ st4 c4,
      (∀ ω'', runS w p (lift r) st3 ω'' = some (.normal, st4, c4)) ∧ decOut st4 = y st3) :
    ∀ ω' st3 c3, runS w p (DepthProgram.depthProg base level copy lift r) st2 ω' =
      some (.normal, st3, c3) →
      ∃ st4 c4, (∀ ω'', runS w p (lift r) st3 ω'' = some (.normal, st4, c4)) ∧
        decOut st4 = y st3 :=
  fun _ st3 _ h => hlift st3 (runS_preserves hfr h)

end Frames

end

end ExactMinCut.Section10.DepthRun

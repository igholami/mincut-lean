import Mathlib
import ExactMinCut.Section10.MachineFaithful
import ExactMinCut.Section09.ScheduleProgram

/-!
# The order of initial-tree insertions does not change the selected forest

The machine writes each batch's initial-tree insertions in **edge order**
(`SchedProg.machS`), while the comparison schedule `MachineFaithful.lumpS` lists batch `0`'s
insertions in **time order** (`zeroTrees`) and later batches as `Finset.toList`. This file shows
the selected (pass) forests agree, so `MachineFaithful.machine_faithful` holds for the machine's
own order.

**Batch `0` (any order).** Batch `0`'s tree insertions open the event list, so every pass starts
them from the empty forest. The initial trees lie in a forest `T` (the predecessor's spanning tree),
so no insertion closes a cycle and every pass selects all of them in any order:

* `pass_trees_fst`: for a list of tree events with edges in a forest `T`,
  `(pass G l).1 = l.toFinset` (duplicates allowed).
* `inp_trees`: tree-only lists reach every pass unchanged.
* `fst_pass_append`: the forest component of a pass depends on its prefix only through the
  prefix's forest.
* **`forest_perm`**: two tree-only prefixes with the same edge set and edges in a forest give the
  same pass forests after **any** common continuation.

**Later batches.** Within a later batch the order *can* matter in general (two tree edges closing
a cycle with earlier occurrences). It does not arise when tree times are pairwise distinct:
`gridTrees_succ_card_le_one` shows that every later batch of the grid schedule then has at most one
tree edge (tree times are batch times, `batchT_surj`), so the two orders coincide as lists.

* **`forest_machS_eq`**: under `Tr ⊆ T` (a forest), `τ` injective on `Tr`, the machine table
  `tb` matching the batches up to `M`, and no trees beyond `M`, the machine's schedule and `lumpS`
  give the same pass forest at every index for every history.
* **`machine_faithful_forest`**: `machine_faithful` for forest functionals with the machine's own
  event order `evsOf (machS (lumpS …) tb M)`.

**Remaining hypothesis.** Distinct tree times (`Set.InjOn τ Tr`) is used for the later batches.
With ties the paper breaks them by edge identifier (the machine's order), whereas `lumpS`/`evAlg`
use `Finset.toList`; equality of forests then is not proved here.
-/

namespace ExactMinCut.Section09.TreeOrder

open Finset ExactMinCut.Graph ExactMinCut.Section08 Classical

section Passes

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E)

/-- The forest step of a pass ignores the remaining list. -/
noncomputable def fstep (F : Finset E) (ev : Event E) : Finset E := (kstep G (F, []) ev).1

lemma kstep_fst (s : Finset E × List (Event E)) (ev : Event E) :
    (kstep G s ev).1 = fstep G s.1 ev := by
  cases ev with
  | tree e => simp only [kstep, fstep]
  | occ e => simp only [kstep, fstep]; split_ifs <;> rfl

lemma foldl_kstep_fst (S : List (Event E)) :
    ∀ s : Finset E × List (Event E), (S.foldl (kstep G) s).1 = S.foldl (fstep G) s.1 := by
  induction S with
  | nil => intro s; rfl
  | cons ev S ih =>
    intro s
    simp only [List.foldl_cons]
    rw [ih, kstep_fst]

/-- The forest of a pass on `X ++ S` depends on `X` only through the forest of `X`. -/
lemma fst_pass_append (X S : List (Event E)) :
    (Section08.pass G (X ++ S)).1 = S.foldl (fstep G) (Section08.pass G X).1 := by
  unfold Section08.pass
  rw [List.foldl_append, foldl_kstep_fst]

/-- Tree-only lists reach every pass unchanged. -/
lemma inp_trees (l : List E) : ∀ i, inp G i (l.map Event.tree) = l.map Event.tree := by
  induction l using List.reverseRecOn with
  | nil => intro i; induction i with
    | zero => rfl
    | succ i ih =>
      change (Section08.pass G (inp G i (([] : List E).map Event.tree))).2 = _
      rw [ih]; rfl
  | append_singleton l e ih =>
    intro i
    rw [List.map_append, List.map_singleton, inp_snoc, ih,
      ite_eq_left (show Surv G i (l.map Event.tree) (.tree e) from trivial)]

/-- **Tree insertions in a forest are all selected, in any order.** -/
lemma pass_trees_fst {T : Finset E} (hT : G.IsForest T) (l : List E) (hl : ∀ e ∈ l, e ∈ T) :
    (Section08.pass G (l.map Event.tree)).1 = l.toFinset := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    have hl' : ∀ e ∈ l, e ∈ T := fun x hx => hl x (List.mem_append_left _ hx)
    have heT : e ∈ T := hl e (by simp)
    rw [List.map_append, List.map_singleton, pass_snoc]
    simp only [kstep]
    rw [ih hl']
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    by_cases hel : e ∈ l.toFinset
    · split_ifs <;> simp [hel]
    · have hsub : l.toFinset ⊆ T.erase e := by
        intro x hx
        refine mem_erase.2 ⟨?_, hl' x (List.mem_toFinset.1 hx)⟩
        rintro rfl
        exact hel hx
      have hnj : ¬G.Joined l.toFinset (G.ends e).1 (G.ends e).2 :=
        fun hj => forest_erase_not_joined hT heT (joined_mono G hsub hj)
      rw [ite_eq_right_iff.2 (fun h => absurd h hnj)]
      ext x
      simp

/-- Survival of an event depends only on the earlier pass forests. -/
lemma surv_congr {l l' : List (Event E)} (h : ∀ j, forest G j l = forest G j l') (i : ℕ)
    (ev : Event E) : Surv G i l ev ↔ Surv G i l' ev := by
  cases ev <;> simp [Surv, h]

/-- **Permuting a tree-only prefix inside a forest does not change any pass forest.** -/
theorem forest_perm {T : Finset E} (hT : G.IsForest T) (l₁ l₂ : List E)
    (h₁ : ∀ e ∈ l₁, e ∈ T) (h₂ : ∀ e ∈ l₂, e ∈ T) (hset : l₁.toFinset = l₂.toFinset)
    (rest : List (Event E)) (i : ℕ) :
    forest G i (l₁.map Event.tree ++ rest) = forest G i (l₂.map Event.tree ++ rest) := by
  -- the inputs of every pass differ only in the prefix
  have key : ∀ rest : List (Event E), ∀ i, ∃ S : List (Event E),
      inp G i (l₁.map Event.tree ++ rest) = l₁.map Event.tree ++ S ∧
        inp G i (l₂.map Event.tree ++ rest) = l₂.map Event.tree ++ S := by
    intro rest
    induction rest using List.reverseRecOn with
    | nil => intro i; exact ⟨[], by simp [inp_trees], by simp [inp_trees]⟩
    | append_singleton rest ev ih =>
      have hf : ∀ j, forest G j (l₁.map Event.tree ++ rest) =
          forest G j (l₂.map Event.tree ++ rest) := by
        intro j
        obtain ⟨S, hS₁, hS₂⟩ := ih j
        unfold forest
        rw [hS₁, hS₂, fst_pass_append, fst_pass_append, pass_trees_fst G hT l₁ h₁,
          pass_trees_fst G hT l₂ h₂, hset]
      intro i
      obtain ⟨S, hS₁, hS₂⟩ := ih i
      refine ⟨S ++ (if Surv G i (l₁.map Event.tree ++ rest) ev then [ev] else []), ?_, ?_⟩
      · rw [← List.append_assoc, inp_snoc, hS₁, List.append_assoc]
      · rw [← List.append_assoc, inp_snoc, hS₂, List.append_assoc]
        congr 2
        exact if_congr (surv_congr G hf i ev).symm rfl rfl
  obtain ⟨S, hS₁, hS₂⟩ := key rest i
  unfold forest
  rw [hS₁, hS₂, fst_pass_append, fst_pass_append, pass_trees_fst G hT l₁ h₁,
    pass_trees_fst G hT l₂ h₂, hset]

end Passes

/-! ### Schedules that differ only in their tree lists -/

section Schedules

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (G : Multigraph V E)

lemma slotEvents_congr {S S' : Schedule E} (htr : ∀ b, 1 ≤ b → S.trees b = S'.trees b) {k : ℕ}
    (hk : 1 ≤ k) (x : ℕ) : slotEvents S k x = slotEvents S' k x := by
  unfold slotEvents
  split_ifs with h
  · have hcard : Fintype.card E ≤ k := Nat.le_of_dvd hk (Nat.dvd_of_mod_eq_zero h)
    have hb : 1 ≤ slotBatch (E := E) k := by
      unfold slotBatch
      exact Nat.div_pos hcard Fintype.card_pos
    rw [htr _ hb]
  · rfl

lemma foldl_congr {S S' : Schedule E} (htr : ∀ b, 1 ≤ b → S.trees b = S'.trees b) (l : List ℕ) :
    ∀ (k : ℕ) (acc : List (Event E)), 1 ≤ k →
      l.foldl (fun (s : ℕ × List (Event E)) x => (s.1 + 1, s.2 ++ slotEvents S s.1 x)) (k, acc) =
        l.foldl (fun (s : ℕ × List (Event E)) x =>
          (s.1 + 1, s.2 ++ slotEvents S' s.1 x)) (k, acc) := by
  induction l with
  | nil => intros; rfl
  | cons x l ih =>
    intro k acc hk
    simp only [List.foldl_cons]
    rw [slotEvents_congr htr hk]
    exact ih (k + 1) _ (by omega)

/-- **Schedules differing only in their batch-`0` tree order** (inside a forest) give the same
pass forests. -/
theorem forest_evsOf_congr {S S' : Schedule E} {T : Finset E} (hT : G.IsForest T)
    (h0 : ∀ e ∈ S.trees 0, e ∈ T) (h0' : ∀ e ∈ S'.trees 0, e ∈ T)
    (hset : (S.trees 0).toFinset = (S'.trees 0).toFinset)
    (htr : ∀ b, 1 ≤ b → S.trees b = S'.trees b) (h : List ℕ) (i : ℕ) :
    forest G i (evsOf S h) = forest G i (evsOf S' h) := by
  cases h with
  | nil => rfl
  | cons x t =>
    have hsplit : ∀ U : Schedule E, evsOf U (x :: t) =
        (U.trees 0).map Event.tree ++ (List.replicate x (Event.occ (slotEdge (E := E) 0)) ++
          (t.foldl (fun (s : ℕ × List (Event E)) y =>
            (s.1 + 1, s.2 ++ slotEvents U s.1 y)) (1, [])).2) := by
      intro U
      unfold evsOf
      rw [List.foldl_cons]
      have hz : slotEvents U 0 x =
          (U.trees 0).map Event.tree ++ List.replicate x (Event.occ (slotEdge (E := E) 0)) := by
        simp [slotEvents, slotBatch]
      simp only [zero_add, List.nil_append, hz]
      rw [foldl_slotEvents, foldl_slotEvents]
      simp [List.append_assoc]
    rw [hsplit S, hsplit S', foldl_congr htr t 1 [] le_rfl]
    exact forest_perm G hT _ _ h0 h0' hset _ i

end Schedules

/-! ### The grid schedule's later batches under distinct tree times -/

section Grid

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {t₀ δ : ℝ}

/-- Under distinct tree times every later batch of the grid schedule has at most one tree edge:
tree times are batch times. -/
theorem gridTrees_succ_card_le_one (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
    (hinj : Set.InjOn τ Tr) (j : ℕ) :
    (gridTrees Γ Tr τ t₀ (j + 1)).length ≤ 1 := by
  unfold gridTrees
  rw [Finset.length_toList, Finset.card_le_one]
  intro f hf f' hf'
  rw [Finset.mem_filter] at hf hf'
  have hexact : ∀ g ∈ Tr, batchT Γ Tr τ t₀ j < τ g → τ g ≤ batchT Γ Tr τ t₀ (j + 1) →
      τ g = batchT Γ Tr τ t₀ (j + 1) := by
    intro g hg h1 h2
    have hmem : τ g ∈ Tset Γ Tr τ t₀ :=
      Or.inr ⟨lt_of_le_of_lt (batchT_ge hΓ hδ ht₀ j) h1, Or.inr ⟨g, hg, rfl⟩⟩
    obtain ⟨k, hk⟩ := batchT_surj hΓ hδ ht₀ hmem
    have hmono := batchT_strictMono (Tr := Tr) (τ := τ) hΓ hδ ht₀
    have hjk : j < k := hmono.lt_iff_lt.1 (hk ▸ h1)
    have hkj : k ≤ j + 1 := hmono.le_iff_le.1 (hk ▸ h2)
    have : k = j + 1 := by omega
    rw [← hk, this]
  exact hinj hf.1 hf'.1 ((hexact f hf.1 hf.2.1 hf.2.2).trans (hexact f' hf'.1 hf'.2.1 hf'.2.2).symm)

end Grid

/-! ### The machine's schedule -/

section Machine

open ExactMinCut.Section09.SchedProg ExactMinCut.Section10.MachineFaithful MeasureTheory
open ExactMinCut.Model ExactMinCut.Probability ExactMinCut.Section09.CountSampler
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section09.ProcessProgram
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.RecursionProgram
  ExactMinCut.Section10.DepthProgram ExactMinCut.Section09.AllCells ExactMinCut.Section09.TZero

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} [Nonempty (Fin m)]
variable {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {cap : Fin m → ℝ} {δ : ℝ}

lemma list_eq_of_len_le_one {l l' : List (Fin m)} (hn : l.Nodup) (hn' : l'.Nodup)
    (hlen : l.length ≤ 1) (hmem : ∀ f, f ∈ l ↔ f ∈ l') : l = l' := by
  have hperm : l.Perm l' := (List.perm_ext_iff_of_nodup hn hn').2 hmem
  have hlen' : l'.length ≤ 1 := hperm.length_eq ▸ hlen
  match l, l', hlen, hlen' with
  | [], [], _, _ => rfl
  | [a], [], _, _ => exact absurd ((hmem a).1 (by simp)) (by simp)
  | [], [b], _, _ => exact absurd ((hmem b).2 (by simp)) (by simp)
  | [a], [b], _, _ =>
    have := (hmem a).1 (by simp)
    simp at this
    rw [this]

/-- **The machine's tree order gives the same pass forests as `lumpS`.** -/
theorem forest_machS_eq (G : Multigraph V (Fin m)) (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)
    {t : ℝ} (ht : 0 < t) {T : Finset (Fin m)} (hT : G.IsForest T) (hTr : Tr ⊆ T)
    (hinj : Set.InjOn τ Tr) {M : ℕ} {tb : ℕ → ℕ}
    (htb : ∀ b ≤ M, ∀ f : Fin m, f ∈ (lumpS Γ Tr τ cap t).trees b ↔ tb f = b + 1)
    (hbeyond : ∀ b, M < b → (lumpS Γ Tr τ cap t).trees b = []) (h : List ℕ) (i : ℕ) :
    forest G i (evsOf (machS (lumpS Γ Tr τ cap t) tb M) h) =
      forest G i (evsOf (lumpS Γ Tr τ cap t) h) := by
  set L := lumpS Γ Tr τ cap t
  have hmach : ∀ b, (machS L tb M).trees b = mtF tb M b := fun b => rfl
  -- every tree of `lumpS` lies in `Tr`
  have hTrL : ∀ b, ∀ e ∈ L.trees b, e ∈ Tr := by
    intro b e he
    rcases b with _ | b
    · simp only [L, lumpS, ↓reduceIte, zeroTrees, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_filter] at he
      obtain ⟨_, _, he, _⟩ := he
      exact he
    · simp only [L, lumpS, Nat.succ_ne_zero, ↓reduceIte, gridSchedule, gridTrees,
        Finset.mem_toList, Finset.mem_filter] at he
      exact he.1
  have hmemM : ∀ b ≤ M, ∀ f : Fin m, f ∈ mtF tb M b ↔ f ∈ L.trees b := by
    intro b hb f
    rw [htb b hb f]
    simp [mtF, hb]
  have hTrM : ∀ b, ∀ e ∈ (machS L tb M).trees b, e ∈ Tr := by
    intro b e he
    rw [hmach] at he
    by_cases hb : b ≤ M
    · exact hTrL b e ((hmemM b hb e).1 he)
    · simp [mtF, hb] at he
  refine forest_evsOf_congr G hT (fun e he => hTr (hTrM 0 e he)) (fun e he => hTr (hTrL 0 e he))
    ?_ ?_ h i
  · ext f
    simp only [List.mem_toFinset, hmach]
    exact hmemM 0 (Nat.zero_le _) f
  · intro b hb
    rw [hmach]
    by_cases hbM : b ≤ M
    · obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
      have hLb : L.trees (j + 1) = gridTrees Γ Tr τ t (j + 1) := by
        simp [L, lumpS, gridSchedule]
      have hndM : (mtF (m := m) tb M (j + 1)).Nodup := by
        simp only [mtF, hbM, ↓reduceIte]
        exact (List.nodup_finRange m).filter _
      have hndL : (L.trees (j + 1)).Nodup := by rw [hLb]; exact Finset.nodup_toList _
      refine list_eq_of_len_le_one ?_ ?_ ?_ (fun f => hmemM _ hbM f)
      · exact hndM
      · exact hndL
      · have h1 := gridTrees_succ_card_le_one hΓ hδ ht hinj j
        rw [← hLb] at h1
        have hperm : (mtF (m := m) tb M (j + 1)).Perm (L.trees (j + 1)) :=
          (List.perm_ext_iff_of_nodup hndM hndL).2 (fun f => hmemM _ hbM f)
        rw [hperm.length_eq]; exact h1
    · rw [hbeyond b (by omega)]
      simp [mtF, hbM]

/-- **`machine_faithful` with the machine's own tree order**, for functionals of the selected
(pass) forest. -/
theorem machine_faithful_forest {w : ℕ} (G : Multigraph V (Fin m)) (hΓ : ∀ a, IsGrid δ (Γ a))
    (hδ : δ < 1) (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    {T : Finset (Fin m)} (hT : G.IsForest T) (hTr : Tr ⊆ T) (hinj : Set.InjOn τ Tr)
    {M : ℕ} {tb : ℕ → ℕ}
    (htb : ∀ b ≤ M, ∀ f : Fin m, f ∈ (lumpS Γ Tr τ cap t).trees b ↔ tb f = b + 1)
    (hbeyond : ∀ b, M < b → (lumpS Γ Tr τ cap t).trees b = [])
    {K B Ev REC : ℕ} {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, ((lumpS Γ Tr τ cap t).mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) =
      y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) (pos : ℕ) (hw2 : 2 < 2 ^ w)
    (g : ℕ × Finset (Fin m) → ENNReal) (hg : ∀ p, g p ≤ 1) :
    let L := Fintype.card (Fin m) + jx Γ Tr τ t x * Fintype.card (Fin m)
    let r := levelR K B y d L
    let P : ℕ × List ℕ → Prop := fun q => Fits (lumpS Γ Tr τ cap t) Ev REC q.2
    let gM : Option (ℕ × List ℕ) → ENNReal := fun o =>
      o.elim 0 fun q => g (q.1, forest G q.1 (evsOf (machS (lumpS Γ Tr τ cap t) tb M) q.2))
    let ε := coins (CountSamplerProgram.Bad r pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw (lumpS Γ Tr τ cap t) K hK0 L)
        (fun q => ({q | ¬ Fits (lumpS Γ Tr τ cap t) Ev REC q.2} : Set _).indicator
          1 q) +
      ENNReal.ofReal (∑ a, cap a * t)
    let algY := ∫⁻ ω, (K : ENNReal)⁻¹ * ∑ i ∈ Finset.range K,
      g (i, forest G i (evAlg Γ Tr τ ω x)) ∂(cellLaw Γ cap)
    ∫⁻ o, gM o ∂(coins.map
        (gOut r pos (2 ^ w - 2) P)) ≤ algY + ε ∧
      algY ≤ ∫⁻ o, gM o ∂(coins.map
        (gOut r pos (2 ^ w - 2) P)) + ε := by
  intro L r P gM ε algY
  have key := machine_faithful (w := w) hΓ hδ hcap ht htx (K := K) (B := B) (Ev := Ev)
    (REC := REC) hy hd hm hK0 hK pos hw2 (fun p => g (p.1, forest G p.1 p.2)) (fun _ => hg _)
  have hgM : gM = fun o => o.elim 0 fun q =>
      (fun p : ℕ × List (Event (Fin m)) => g (p.1, forest G p.1 p.2))
        (q.1, evsOf (lumpS Γ Tr τ cap t) q.2) := by
    funext o
    cases o with
    | none => rfl
    | some q =>
      simp only [gM, Option.elim]
      rw [forest_machS_eq G hΓ hδ ht hT hTr hinj htb hbeyond]
  rw [hgM]
  exact key

end Machine

end ExactMinCut.Section09.TreeOrder

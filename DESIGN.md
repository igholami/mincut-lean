# Design notes

This document records the architectural decisions of the formalization of *Exact Minimum Cut with
Iterated-Logarithmic Overhead* (M. Hajiaghayi) and the investigation behind them.

## Toolchain and dependencies

* **Lean `v4.34.0`, Mathlib tag `v4.34.0`** (commit `5ed2965256430c3649e86755f9576b54eca72435`),
  pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. Mathlib's prebuilt cache is
  obtained with `lake exe cache get`.
* Project layout follows Mathlib-dependent research projects (`lean-liquid`, `teorth/analysis`,
  Massot's `leanblueprint` template): one library `ExactMinCut`, a generated root module importing
  every file (`scripts/gen_root.sh`), and `autoImplicit = false`.
* **WordRAM** (<https://github.com/mahdi-jfri/WordRam>, inspected at `dad802a`) pins Lean `v4.35.0`
  and a Mathlib commit (`56a0058`) incompatible with ours, and its trusted model has only `ℕ` words.
  Section 4 of the paper requires *opaque real registers* that admit only copying, addition,
  subtraction and comparison, and *individually charged* fair bits (WordRAM's `rand` draws a whole
  word at unit cost). Extending WordRAM's model would invalidate its proved program logic, so we do
  **not** depend on it. Instead `ExactMinCut/Model/Machine.lean` is a new trusted core adapted from
  WordRAM's `Model.lean` (Apache 2.0): the same deep embedding (programs as data, fuel-bounded
  big-step `exec`, `RunsTo`, `coins = infinitePi` of fair bits), extended with a real memory, real
  registers, `RExpr` (zero/register/load/add/sub only), comparisons `rlt`/`rle` into words, a
  `flip` statement producing a single bit at unit cost, and a space high-water mark. Probability
  lemmas about `coins` (`Probability/Coins.lean`) are adapted from WordRAM's `Coins.lean`.

## Separation of specification and execution

* **Mathematical layer.** Distributions, probabilities and analytic quantities (`x/D`, Poisson
  means, exponential arrival times, logarithms) live in Mathlib's `ℝ`, `Measure`, `PMF`.
* **Executable layer.** Algorithms are programs of `Model.Machine`; they cannot divide or take
  logarithms of capacities because the syntax has no such operation. For example
  `Section04/Lemma_4_1.lean` defines the ratio coin's digit recurrence using only `+`, `-` and `≤` on
  reals, and proves that the resulting bit-stream procedure has law exactly `x/D` under `coins`.

## Graphs

`Graph/Multigraph.lean`: edges are elements of a finite type `E` with an `ends` map, so parallel
edges and loops are representable and **edge identities are preserved by contraction**
(`quotient` keeps `E`). Cuts are nonempty proper vertex finsets; `minCut` is an `inf'` over cuts.
Equation (10) (`minCut_le_minCut_quotient`) and the descent of a pure cut
(`isMinCut_quotient_of_descends`) are proved here.

## Probability

* `coins` (fair bits) is the probability space of every randomized program.
* Finite independent sampling uses `Measure.pi` of Bernoulli laws (`Probability/BernoulliProduct`).
* Two-stage computations (parent history, fresh child randomness) are `Measure.bind` with a Markov
  kernel (`Probability/Composition`); this is how "guarantees apply conditionally on the complete
  parent history" is expressed without any independence assumption across levels.
* Poisson laws reuse Mathlib's `ProbabilityTheory.poissonMeasure` (superposition:
  `poissonMeasure_conv_poissonMeasure`).
* Concentration: a multiplicative Chernoff lower tail is proved from the binomial theorem
  (`Probability/Chernoff`); Hoeffding (available in Mathlib) is too weak for the tiny `p` of §6.3.

## Definition 8.1

`Section08/Definition_8_1.lean` fixes a `TreeLaw` (a probability measure on edge sets, a.s. a
spanning tree) *before* the universally quantified marked set `B` or cut `S`; each guarantee is a
separate per-set probability bound. This is the quantifier order the paper requires.

## Conventions

* Indices of forests are `0, …, K-1` in Lean (`1, …, K` in the paper); docstrings state the shift.
* Every numbered item has its own file `SectionXX/Kind_X_Y.lean`; supporting files have
  descriptive names. Numerical inequalities of a section are collected in `SectionXX/Numerics.lean`
  and referenced from the item files that use them.

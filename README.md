# Lean 4 formalization: *Exact Minimum Cut with Iterated-Logarithmic Overhead*

Formalization of *Exact Minimum Cut with Iterated-Logarithmic Overhead* in Lean 4 with Mathlib.

## Versions

* Lean `v4.34.0` (`lean-toolchain`)
* Mathlib `v4.34.0` (commit `5ed2965`, `lake-manifest.json`)

## Build and verify

```sh
lake exe cache get      # download prebuilt Mathlib
lake build              # build every module (the root ExactMinCut.lean imports all files)
scripts/audit.sh        # forbidden-token scan + `#print axioms` on audited declarations
```

`scripts/audit.sh` fails if any `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`,
`implemented_by` or `extern` appears, or if an audited declaration depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound`. The audited declarations are listed in
`scripts/audit_decls.txt`.

## Computational model

`ExactMinCut/Model/Machine.lean` is the trusted core: a randomized comparison–addition word RAM
with opaque real registers, as in Section 4 of the paper. Words are bounded by `2^w` with
`w = c·(⌊log₂(n+m+2)⌋+1)`; reals admit only `0`, copy, `+`, `-` and comparisons; each fair bit
(`flip`) costs one operation; time is the operation count and space a memory high-water mark.
Its design is adapted from WordRAM (<https://github.com/mahdi-jfri/WordRam>, Apache 2.0,
revision `dad802a`); see `DESIGN.md` for the differences and why WordRAM is not a dependency.

## Layout

```
ExactMinCut/
  Model/          trusted machine model
  Foundations/    iterated logarithms, depth s(n), log*
  Graph/          multigraphs with edge identities, cuts, quotients, spanning trees
  Probability/    fair bits, Bernoulli products, Chernoff, two-stage composition
  Section04/ … Section10/   one file per numbered paper item, plus supporting files
scripts/          build checks, root generation, audit
```

## Further documents

* `DESIGN.md` — architecture, model, library reuse.
* `REFERENCES.md` — provenance of external results.

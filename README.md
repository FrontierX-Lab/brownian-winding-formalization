# Brownian Winding Formalization

A Lean 4 and Mathlib formalization of [*Points around which planar Brownian motion winds n times: almost sure asymptotics at a single level*](source/metadata.json).

The formalization includes the exact identity that the $k^{-2}$ coefficient in the Brownian bridge winding law equals the expected occupation density divided by $2\pi$. See [the Lean proof](BrownianWinding/BridgeOccupationCoefficient.lean).

**Full Verso Blueprint dependency graph**

[![Full dependency graph exported from Verso Blueprint](docs/assets/dependency-graph.svg)](docs/assets/dependency-graph.svg)

## Stage two: verified results

The formalization covers 50 registered targets across Sections 1–8, including 48 results and supporting claims contributed by the paper. It covers almost-sure and $L^p$ rates for single winding sectors, Werner’s initial-angle convention, Brownian loop sector moments, Brownian motion sector means, cumulative winding areas, and weak convergence of sector measures to the path occupation measure. The [target table](TARGETS.md) and [Lean statement mapping](LEAN_STATEMENT_MAPPING.md) record the scope and declarations.

The stage-two acceptance snapshot passed `lake build` and an axiom-dependency audit covering 221 registered declarations. The audit found zero `sorry` dependencies and zero custom axioms. The six main declarations are collected in [`CanonicalPaperResults.lean`](BrownianWinding/CanonicalPaperResults.lean). See the [acceptance record](STAGE2_ACCEPTANCE.md), [Lean audit](audit/validation.json), and [Blueprint audit](audit/blueprint-validation.json).

The build uses the versions pinned in `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get
lake build
```

## Interactive Verso Blueprint

Build and serve the Blueprint from the repository root.

```bash
lake exe vbp build
python3 -m http.server 8000 --bind 127.0.0.1 --directory _out/site/html-multi
```

Open the [Dependency Graph page](http://127.0.0.1:8000/Dependency-Graph/) to explore dependencies and follow links from the paper’s results to their Lean declarations.

## Stage one: conditional proofs

Stage one formalized the paper’s proof chain with two open external proof obligations for the bridge winding atom and the logarithmic-cover endpoint density. Stage two discharged all 14 registered obligations, constructed the required probability laws, and instantiated the main theorems under the canonical planar Wiener measure and Brownian loop law. See the [stage-one acceptance record](STAGE1_ACCEPTANCE.md) and the [obligation registry](audit/obligations.json).

Licensed under the [Apache License 2.0](LICENSE).

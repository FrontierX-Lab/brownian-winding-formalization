# Brownian Winding Formalization

A Lean 4 and Mathlib formalization of *Points around which planar Brownian motion winds n times: almost sure asymptotics at a single level*.

The [main results](BrownianWinding/CanonicalPaperResults.lean) instantiate Theorem 1.1, Remark 1.2, Corollary 1.3, Proposition 1.4, Corollary 1.5 and Theorem 1.6 for the canonical planar Wiener measure and its rooted bridge. They cover single winding sectors, Werner’s convention, loop moments, sector means, cumulative areas and convergence to the occupation measure.

The [bridge coefficient proof](BrownianWinding/BridgeOccupationCoefficient.lean) identifies the coefficient of $k^{-2}$ in the bridge winding law with the expected occupation density divided by $2\pi$.

[![Verso Blueprint dependency graph with 58 completed nodes and 153 mathematical dependencies](docs/assets/dependency-graph.svg)](docs/assets/dependency-graph.svg)

## Verification

The [target table](TARGETS.md) covers Sections 1–8. Of 50 targets, 48 are paper contributions, including nine definitions. The other two are the lifted density formula and a Borel–Cantelli result from Mathlib. Section 9 contains open questions and falls outside this scope.

| Acceptance snapshot | Registered Lean declarations | Declarations depending on `sorryAx` | Blueprint nodes complete with dependencies |
| --- | ---: | ---: | ---: |
| [Stage one](STAGE1_ACCEPTANCE.md) | 200 | 21 | 34 of 59 |
| [Stage two](STAGE2_ACCEPTANCE.md) | 221 | 0 | 58 of 58 |

Stage one left two external proof obligations open, the bridge winding atom and the endpoint density on the logarithmic cover. Both were proved in stage two. The [final Lean audit](audit/validation.json) found no custom axioms. The [declaration mapping](LEAN_STATEMENT_MAPPING.md) connects each target to Lean.

Stage two began with [15 obligations](reports/S2-bootstrap.md). The [direct density proof](BrownianWinding/LiftedDensityFromGrid.lean) replaced a proposed skew-product derivation. That alternative is [archived](audit/historical-external-inputs.json). All [14 active obligations](audit/obligations.json) are resolved. The Blueprint counts mathematical dependencies separately from implementation tasks.

## Build and explore

The repository pins Lean 4.34.1 and its dependencies in `lean-toolchain` and `lake-manifest.json`. With Lean and Lake available through elan, run these commands from the repository root.

```bash
lake exe cache get
lake build
lake exe vbp build
lake exe vbp check
python3 -m http.server 8000 --bind 127.0.0.1 --directory _out/site/html-multi
```

Open the [dependency graph](http://127.0.0.1:8000/Dependency-Graph/) to inspect nodes, or the [Blueprint summary](http://127.0.0.1:8000/Blueprint-Summary/) for completion counts. The [static graph](docs/assets/dependency-graph.svg) is also available without running a server.

## Audit records

The [pipeline history](audit/state.json) records the original formalization project’s commits. This repository packages its proofs and acceptance records. The [paper metadata](source/metadata.json) identifies the original PDF by SHA-256. The PDF itself is omitted. The build uses the Blueprint’s page references without reading the PDF.

- Stage one covers [initialization](reports/G0_instance.md), [targets and dependencies](reports/G1A_verso.md), [statements](reports/G1B_verso_statements.md), [proofs](reports/G1C_verso_proofs.md) and [acceptance](reports/G1_acceptance.md).
- Stage two covers [initialization](reports/S2-bootstrap.md), [proofs and instantiation](reports/S2-run-001.md) and [acceptance](reports/G2_acceptance.md).

The [current Blueprint audit](audit/blueprint-validation.json) covers the files shipped here. The [original G2 Blueprint audit](reports/audits/G2_blueprint-validation.json) includes the original PDF in its input fingerprint. Individual [development logs](reports/audits/) can show obligations that were open at the time of a particular check. Machine names and local user paths have been redacted where needed.

Licensed under the [Apache License 2.0](LICENSE).

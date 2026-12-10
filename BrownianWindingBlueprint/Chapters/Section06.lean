import Verso
import VersoManual
import VersoBlueprint
import BrownianWinding.Geometry
import BrownianWinding.Mesh
import BrownianWinding.MeshBridgeExit
import BrownianWinding.MeshEstimates
import BrownianWinding.MeshTarget

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Conditional confinement and the conditional mean" =>

:::lemma_ "T-confinement" (tags := "paper_new") (lean := "BrownianWinding.meshBridgeExit, BrownianWinding.confinedProduct_event_error")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "12"
      citation := "§6, (6.1), p.12"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Independent confinement and total variation.* On G\_n each short bridge exits D\_i with probability at most C exp(−R²/C). Separately conditioning each coordinate on staying in its disk preserves the product structure and moves a product of M coordinate laws by at most Mη in total variation.

Paper reference §6, (6.1), p.12.

*Conditions.* Motion and loop, uniform good vertices and any chosen subset of M≤T coordinates.

Statement dependencies {uses "T-mesh"}[].

Related references {bpref "T-lem-5.1"}[].
:::

:::proof "T-confinement"
Separate affine interpolation from the pinned Wiener residual. The increment bound keeps the chord at most ρ/2 from its left vertex. Control exit by the supremum of the residual. Replacing one coordinate law by its normalized restriction costs its exit probability, and telescoping the product gives the total variation bound.

Proof dependencies {uses "EXT-wiener-coordinate-maximal"}[].
:::

:::lemma_ "T-index-sum" (tags := "paper_new") (lean := "BrownianWinding.gluedIndex_eq_sum, BrownianWinding.meshTargetIndex_displacement")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "12"
      citation := "§6, (6.2), p.12"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Decomposition and target index.* For confined bridges and y off tube and trace, n\_W=n\_Γ+Σ\_(i:y∈Dᵢ)Nᵢ. Target v=τ\_n−n\_Γ has |v−n|≤Cβ log²|n|+1; for angular sector τ\_n=n+1\_\{φ₀\<0\}.

Paper reference §6, (6.2), p.12.

*Conditions.* Polygon, bridges and return chords use same counterclockwise degree; τ\_n for Werner is within one of n.

Statement dependencies {uses "T-sectors"}[], {uses "T-mesh"}[].

Related references {bpref "T-lem-5.1"}[].
:::

:::proof "T-index-sum"
The closed path has the polygon index plus the sum of the chord-closed bridge indices. Convexity makes every inactive bridge index vanish. Subtract the polygon index from the selected sector index to get the target of the active sum.
:::

:::lemma_ "T-pointwise-confined" (tags := "paper_new") (lean := "BrownianWinding.pointwiseConfinedSector")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "12"
      citation := "§6, (6.4), p.12"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Conditional pointwise sector probability.* Off the polygon tube write $`C_*(y)=\sum_{i:y\in D_i}c_i(y)` and let $`m(y)` count those active disks.
For the confined conditional law,
$$`\left|P\{y\in S_n^{\mathrm{conf}}\mid(z_j)\}-\frac{C_*(y)}{n^2}\right|
   \le C b_{|n|}\frac{C_*(y)}{n^2}+m(y)\eta.`

Paper reference §6, (6.4), p.12.

*Conditions.* On G\_n, y off tube, signed high n, constants uniform in y and good vertices.

Statement dependencies {uses "T-rate"}[], {uses "T-kernel"}[].
:::

:::proof "T-pointwise-confined"
Off the tube use the endpoint-distance bound to control the logarithmic atom scale, and use the overlap bound to control the number of active coordinates. Apply the local sum-atom estimate to the original bridge laws and use the active-coordinate variation estimate to transfer it.

Proof dependencies {uses "T-index-sum"}[], {uses "T-confinement"}[], {uses "T-lem-2.2"}[], {uses "T-cor-4.3"}[].
:::

:::lemma_ "T-mass-loss" (tags := "paper_new") (lean := "BrownianWinding.confinedCoefficientMassEstimates")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "12"
      citation := "§6, (6.5)–(6.7), pp.12–13"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "13"
      citation := "§6, (6.5)–(6.7), pp.12–13"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Integrated errors and lost coefficient mass.* Integrated pointwise error ≤C\[b\_|n|+n²R²η+n²α\]. Coefficient mass lost outside disks ≤η/(2π); on tube ≤CTα\[1+log₊(πh/α)\]. These geometric errors have orders in (6.7).

Paper reference §6, (6.5)–(6.7), pp.12–13.

*Conditions.* Uniform good vertices; both signs; geometry errors n²α=O(n⁻³³√log n) and Tα\[1+log₊(πh/α)\]=O(n⁻²⁵(log n)^(3/2)).
:::

:::proof "T-mass-loss"
Integrate the pointwise sector error off the tube and use the sum of disk areas to bound the variation term. The occupation identity controls mass omitted outside the disks by their exit probabilities. Apply the small-set bound on the tube and substitute its area estimate.

Proof dependencies {uses "T-pointwise-confined"}[], {uses "T-prop-3.1"}[], {uses "T-lem-3.3"}[], {uses "T-confinement"}[], {uses "T-mesh-tube-volume"}[].
:::

:::proposition "T-prop-6.1" (tags := "paper_new") (lean := "BrownianWinding.confinedConditionalMean")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "12"
      citation := "Proposition 6.1, (6.3), pp.12–13"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "13"
      citation := "Proposition 6.1, (6.3), pp.12–13"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Conditional mean.* On $`G_{|n|}`, the conditional mean in the confined product satisfies
$$`\left|2\pi n^2\mathbb E[A_n^{\mathrm{conf}}\mid(z_j)]-1\right|\le C_\beta b_{|n|}.`

Paper reference Proposition 6.1, (6.3), pp.12–13.

*Conditions.* Signed |n|≥3; constant independent of good vertex configuration.

Statement dependencies {uses "T-sectors"}[], {uses "T-rate"}[].
:::

:::proof "T-prop-6.1"
Start from the original total coefficient mass 1/(2π). Restore the coefficient mass on the ignored sets and combine the integrated error with the decay of the exit probability as κ increases.

Proof dependencies {uses "T-mass-loss"}[], {uses "T-prop-3.1"}[], {uses "T-lem-3.3"}[], {uses "T-confinement"}[].
:::

:::lemma_ "T-mesh-disintegration" (tags := "paper_new") (lean := "BrownianWinding.meshBridgeDisintegration")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "12"
      citation := "§6, p.12, first paragraph before (6.1)"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Disintegration into independent short bridges.* Conditional on the mesh vertices, the short paths have the product of the bridge laws with duration h and consecutive vertex endpoints.

Paper reference §6, p.12, first paragraph before (6.1).

*Conditions.* The original law is motion or the unit loop. Equivalently test the conditional law against every bounded measurable functional.

Statement dependencies {uses "T-path"}[], {uses "T-mesh"}[].
:::

:::proof "T-mesh-disintegration"
Given the vertices, factor the path law over the short cells and identify the residual processes in distinct cells as independent Brownian bridges with the corresponding endpoints.

Proof dependencies {uses "T-heat"}[].
:::


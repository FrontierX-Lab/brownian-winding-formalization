import Verso
import VersoManual
import VersoBlueprint
import BrownianWinding.MainResult
import BrownianWinding.ConfinedWeightedConcentration
import BrownianWinding.WeightedSectorTail

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Spatial distribution of a single sector" =>

:::lemma_ "T-weighted-concentration" (tags := "paper_new") (lean := "BrownianWinding.confinedWeightedConcentration")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "14"
      citation := "§8, p.14, bounded differences for the weighted sector"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Weighted conditional concentration.* For a measurable test bounded in absolute value by $`M>0`,
the deviation of the normalized sector integral from its confined conditional mean exceeds $`a\ge 0`$
with probability at most
$$`2\exp\!\left(-\frac{a^2T}{2\pi^4 n^4 M^2R^4}\right).`

Paper reference §8, p.14.

*Conditions.* Good mesh and positive range parameter, either sign with absolute level at least three.

Statement dependencies {uses "T-mesh"}[], {uses "T-occupation"}[].
:::

:::proof "T-weighted-concentration"
Under each confined bridge law the endpoint and confinement conditions hold almost surely.
On their product, replacing a bridge changes the normalized sector integral by at most
$`2\pi^2n^2 M R^2/T`. Squaring, summing over the mesh, and applying bounded differences gives the exponent.

Proof dependencies {uses "EXT-bounded-differences"}[], {uses "T-confined-oscillation"}[].
:::

:::lemma_ "T-weighted-conditional-mean" (tags := "paper_new") (lean := "BrownianWinding.meshExpectedOccupation_close_to_meshOccupationSum, BrownianWinding.confinedWeightedMean_close_to_expectedOccupation, BrownianWinding.confinedWeightedMean_sectorRate")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "14"
      citation := "§8, p.14, conditional mean and bridge occupation"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Weighted conditional mean.* The mean normalized sector integral under confinement differs from the original bridge occupation mean by at most a constant times $`\lVert f\rVert_\infty b_{|n|}` on a good mesh. The original occupation mean differs from the left mesh sum by at most $`L\rho+2\lVert f\rVert_\infty\eta` for a test with Lipschitz constant $`L`.

Statement dependencies {uses "T-mesh"}[], {uses "T-occupation"}[].
:::

:::proof "T-weighted-conditional-mean"
Integrate the signed test against the pointwise conditional sector estimate and bound the error by its uniform norm. Restore the coefficient mass on the tube and outside each confinement disk. The bridge occupation identity identifies the recovered spatial integral. Approximate each bridge occupation by its starting value and sum over the unit-time mesh.

Proof dependencies {uses "T-pointwise-confined"}[], {uses "T-mass-loss"}[], {uses "T-prop-3.1"}[], {uses "T-confinement"}[].
:::

:::lemma_ "T-weighted-occupation-mesh" (tags := "paper_new") (lean := "BrownianWinding.meshOccupation_glueMesh_close_of_confined")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "14"
      citation := "§8, p.14, occupation on every confined path"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Occupation on a confined mesh path.* For a test with Lipschitz constant $`L`, the unit-time occupation of the glued path differs from the left mesh sum by at most $`L\rho`.

Statement dependencies {uses "T-mesh"}[], {uses "T-occupation"}[].
:::

:::proof "T-weighted-occupation-mesh"
On each mesh interval, the glued path is the corresponding short bridge and lies in the disk around its left vertex. Integrate the Lipschitz bound on each interval and add the intervals, whose lengths sum to one.

Proof dependencies {uses "T-confinement"}[].
:::

:::lemma_ "T-weighted-tail" (tags := "paper_new") (lean := "BrownianWinding.weightedSectorTail")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "14"
      citation := "§8, p.14"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Weighted sector minus occupation.* For bounded Lipschitz f, weighted conditional pointwise integration and concentration give a tail of form (7.2) for μ\_n(f)−ν\_W(f). The bridge occupation mean and left-endpoint Riemann sum differ by ≤Lip(f)ρ+2‖f‖∞η.

Paper reference §8, p.14.

*Conditions.* Both signs; constants can depend on f and β; all stated conventions.

Statement dependencies {uses "T-occupation"}[].

Related references {bpref "T-concentration"}[], {bpref "T-tail"}[].
:::

:::proof "T-weighted-tail"
Multiply the pointwise error by a bounded Lipschitz test and integrate. Restore the omitted coefficient mass and compare the bridge occupation with the left-endpoint sum. Apply bounded differences with the weighted coordinate oscillation and transfer to the original law and occupation.

Proof dependencies {uses "T-weighted-conditional-mean"}[], {uses "T-weighted-occupation-mesh"}[], {uses "T-weighted-concentration"}[], {uses "T-mesh-disintegration"}[], {uses "T-lem-5.1"}[], {uses "T-confinement"}[].
:::


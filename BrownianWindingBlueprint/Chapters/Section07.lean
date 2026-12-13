import Verso
import VersoManual
import VersoBlueprint
import BrownianWinding.ConfinedBoundedDifference
import BrownianWinding.MainResult
import BrownianWinding.MeanEstimates
import BrownianWinding.ConfinedConcentration
import BrownianWinding.RadiusBound
import BrownianWinding.SectorAreaMoment
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Concentration and single-level estimates" =>

:::lemma_ "T-concentration" (tags := "paper_new") (lean := "BrownianWinding.confinedConcentration")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "13"
      citation := "§7, (7.1), p.13"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Confined bounded differences.* Under the confined conditional product, the upper bound on the probability of a deviation exceeding $`a>0` from the conditional mean of $`2\pi n^2 A_n^{\mathrm{conf}}` is
$$`2\exp\!\left(-\frac{a^2 T}{2\pi^4 n^4 R^4}\right).`

Paper reference §7, (7.1), p.13.

*Conditions.* On G\_n for a\>0; changing one bridge only affects its disk, area at most πR²/T.

Statement dependencies {uses "T-mesh"}[], {uses "T-sectors"}[].

Related references {bpref "T-confinement"}[], {bpref "T-index-sum"}[].
:::

:::proof "T-concentration"
Apply the bounded-differences inequality to the product of confined bridges. Each coordinate oscillation of the normalized area is at most 2π²n²R²/T, giving the claimed exponent after summing its square. In Lean, use the constant-one specialization of the weighted estimate.

Proof dependencies {uses "EXT-bounded-differences"}[], {uses "T-confined-oscillation"}[], {uses "T-weighted-concentration"}[].
:::

:::lemma_ "T-tail" (tags := "paper_new") (lean := "BrownianWinding.singleLevelTail")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "13"
      citation := "§7, (7.2), p.13"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Unconditional tail under the original path law.* For $`X_n=2\pi n^2 A_n-1`, the original-law estimate is
$$`P\{|X_n|>C_\beta b_{|n|}\}\le C_\beta |n|^{-\beta}
     +2\exp\!\left(-\frac{|n|^4(\log |n|)^{24}}{C_\beta}\right).`

Paper reference §7, (7.2), p.13.

*Conditions.* For every β\>0 with fixed Cβ uniform in signed n, |n|≥3.

Statement dependencies {uses "T-rate"}[].
:::

:::proof "T-tail"
Use the conditional mean estimate and concentration with threshold b\_|n| on the good vertex event. Transfer the event to the original law at cost Tη and account for the bad vertex probability. The conditional mean uses the registered {bpref "EXT-yor-bridge-atom"}[] through the bridge winding kernel.

Proof dependencies {uses "T-concentration"}[], {uses "T-prop-6.1"}[], {uses "T-confinement"}[], {uses "T-lem-5.1"}[], {uses "T-mesh-disintegration"}[].
:::

:::lemma_ "T-area-bound" (tags := "paper_new") (lean := "BrownianWinding.sectorArea_le_radius, BrownianWinding.sectorArea_moment_bound")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "13"
      citation := "§7, (7.3), p.13"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Path radius gives crude moment bound.* For W\*=sup\_s|W\_s|, 0≤A\_n≤π W\*² and ‖2πn² A\_n−1‖\_(2p)≤C\_p n².

Paper reference §7, (7.3), p.13.

*Conditions.* Both signs |n|≥2; all included conventions; W\* has Gaussian tail.

Statement dependencies {uses "T-path"}[], {uses "T-sectors"}[].

Related references {bpref "T-loop-half-comparison"}[].
:::

:::proof "T-area-bound"
A point outside the path-radius disk sees the curve in a half-plane avoiding that point, so no high sector occurs there. The Gaussian path-radius tail gives the coarse normalized moment estimate.

Proof dependencies {uses "EXT-wiener-coordinate-maximal"}[].
:::

:::theorem "T-borel-cantelli" (tags := "mathlib_existing") (lean := "MeasureTheory.ae_finite_setOfPred_mem")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "13"
      citation := "§7–8, pp.13–14"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "14"
      citation := "§7–8, pp.13–14"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*First Borel–Cantelli.* For measurable events with summable probabilities, almost every outcome belongs to only finitely many.

Paper reference §7–8, pp.13–14.

*Conditions.* Probability-measure special case of the available measure-theory result.

*Source.* Mathlib.MeasureTheory.OuterMeasure.BorelCantelli (measure\_limsup\_atTop\_eq\_zero and ae\_eventually\_notMem)
:::

:::proof "T-borel-cantelli"
Summability of the measures of the signed-level bad events ensures that almost every path occurs in only finitely many such events.
:::

:::lemma_ "T-series-tail" (tags := "paper_new") (lean := "BrownianWinding.inverseSquareTail_scaled_error, BrownianWinding.logPowerCubicTail_bound")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "14"
      citation := "Proof of Corollary 1.5, p.14"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Reciprocal and log-power tails.* Σ\_(k≥N)k⁻²=1/N+1/(2N²)+O(N⁻³), and Σ\_(k≥N)(log k)^13/k³=O((log N)^13/N²).

Paper reference Proof of Corollary 1.5, p.14.

*Conditions.* N→∞, with constants expandable to all N≥3.
:::

:::proof "T-series-tail"
Obtain the second-order reciprocal-square tail by integral comparison with a midpoint correction. Bound the logarithmic cubic tail by integrating a decaying inverse power with logarithmic weight.
:::

:::lemma_ "T-confined-oscillation" (tags := "paper_new") (lean := "BrownianWinding.mem_sector_glueMesh_iff_off_cell_disk, BrownianWinding.sectorArea_glueMesh_bounded_difference, BrownianWinding.sectorIntegral_glueMesh_bounded_difference, BrownianWinding.sectorMeasureIntegral_glueMesh_bounded_difference")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "13"
      citation := "§7, p.13, proof of (7.1); §8, p.14"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "14"
      citation := "§7, p.13, proof of (7.1); §8, p.14"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Changing one confined bridge.* Replacing one confined bridge with another having the same endpoints changes the sector only inside its confinement disk. The unweighted area changes by at most πR²/T. For a bounded measurable test f, the change of μ\_n(f) is at most 2πn²‖f‖∞ times the disk area.

Paper reference §7, p.13, proof of (7.1); §8, p.14.

*Conditions.* Sector membership off the disk is unchanged for all three conventions. The area and integral bounds apply for absolute winding level at least two.

Statement dependencies {uses "T-mesh"}[], {uses "T-sectors"}[].
:::

:::proof "T-confined-oscillation"
The old bridge followed by the reversed replacement curve is closed inside its disk and has zero index outside it. Sector membership there is unchanged. Integrate the area or the bounded test function on the disk.

Proof dependencies {uses "T-index-sum"}[].
:::


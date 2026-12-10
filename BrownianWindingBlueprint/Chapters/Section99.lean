import Verso
import VersoManual
import VersoBlueprint
import BrownianWinding.BoundedDifferences
import BrownianWinding.FreedmanSums
import BrownianWinding.G2.BesselRepresentations
import BrownianWinding.GaussianWalkKac
import BrownianWinding.LiftedDensityFromGrid
import BrownianWinding.LoopRadialYor
import BrownianWinding.External.WienerSupremum
import BrownianWinding.External.YorBridgeLaw

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "External inputs" =>

*Historical reference EXT-skew-bessel.* The proof of Proposition 2.1 on p. 6 of the paper uses the planar Brownian skew product, with an independent angular Brownian motion and a radial Bessel process under the inverse-squared-radius time change. See Revuz and Yor, Continuous Martingales and Brownian Motion, 3rd ed. (1999), Ch. V §2 and Ch. XI §1; Yor (1980), pp. 71–95.

:::theorem "EXT-bessel-dlmf" (tags := "external_known") (lean := "BrownianWinding.besselRepresentations")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "6"
      citation := "Proposition 2.1, Bessel transition density, p.6"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "7"
      citation := "Proposition 2.1 proof, modified Bessel integral representations, p.7"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*EXT-bessel-dlmf.* Defining gamma series and Schläfli integral formula for I\_ν, and the integral representation of K₀.

*Conditions.* Positive argument, real ν≥0 for I\_ν; ν=0 for K\_ν.

*Source.* NIST DLMF §§10.25, 10.32, equations 10.25.2, 10.32.4 and 10.32.9. [Publisher or library record](https://dlmf.nist.gov/10.32).
:::

:::proof "EXT-bessel-dlmf"
Use the gamma-series definition of I\_ν, the Schläfli identity for nonnegative real order, and the order-zero integral definition of K₀.
:::

:::theorem "EXT-loop-mean" (tags := "external_known") (lean := "BrownianWinding.loopChordSectorArea_mean")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "3"
      citation := "Introduction, exact mean in discussion (iii), p.3"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "14"
      citation := "Proofs of Corollaries 1.3 and 1.5, p.14"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*EXT-loop-mean.* Unit planar Brownian loop area of cyclic winding n≠0 has exact mean 1/(2πn²).

*Conditions.* Unit rooted planar Brownian bridge from 0 to 0 and n∈ℤ≠0.

*Source.* Garban and Trujillo Ferreras (2006), The expected area of the filled planar Brownian loop is π/5, Theorem 5.1. [Publisher or library record](https://arxiv.org/abs/math/0504496).
:::

:::proof "EXT-loop-mean"
Integrate the exact loop atom in squared radial coordinates. The angular kernel reduces to a difference of two Cauchy resolvents against the weight $`(1+\cosh s)^{-1}`. The beta integral gives the cosine transform of that weight and the final reciprocal-square expression.

Proof dependency {uses "EXT-yor-bridge-atom"}[].
:::

:::theorem "EXT-kac-moments" (tags := "external_known") (lean := "BrownianWinding.gaussianWalk_kac_moment_bound")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "6"
      citation := "Introduction to Section 2, discussion of probabilistic tools, p.6"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "11"
      citation := "Proof of Lemma 5.1, Kac moment bound (5.3), p.11"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*EXT-kac-moments.* For the finite Gaussian walk, the kth occupation moment is at most k!Uᵏ when U bounds the full walk potential.

*Conditions.* The occupation test is measurable with values in \[0,1\]. The potential bound is uniform in the starting point and the sampled walk has at most the full horizon.

*Source.* Fitzsimmons and Pitman (1999), Kac's moment formula and the Feynman–Kac formula for additive functionals of a Markov process, equations (1)–(4), pp.118–121. [Publisher or library record](https://www.stat.berkeley.edu/~pitman/kac.pdf).
:::

:::proof "EXT-kac-moments"
Use the time-ordering formula for the nonnegative additive walk functional, with repeated observation indices included.
:::

:::theorem "EXT-freedman" (tags := "external_known") (lean := "BrownianWinding.measure_abs_sum_le_freedman")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "6"
      citation := "Introduction to Section 2, discussion of probabilistic tools, p.6"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "11"
      citation := "Proof of Lemma 5.1, polygonal winding, p.11"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*EXT-freedman.* Exponential tail of bounded-increment martingales on the event of bounded predictable quadratic variation.

*Conditions.* Bounded increments and predictable variance; derive the precise restricted range and constants appearing in §5.

*Source.* Freedman (1975), On Tail Probabilities for Martingales, Theorem (1.6) and exponential-supermartingale Lemma (1.3).
:::

:::proof "EXT-freedman"
Use the exponential supermartingale for bounded martingale increments with the predictable quadratic variation appearing in the exponent.
:::

:::theorem "EXT-bounded-differences" (tags := "external_known") (lean := "BrownianWinding.finite_boundedDifferences")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "13"
      citation := "Proof of (7.1), McDiarmid inequality, p.13"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "14"
      citation := "Proof of Theorem 1.6, weighted use of (7.1), p.14"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*EXT-bounded-differences.* Independent bounded-differences inequality with exponent −2a²/Σ cᵢ².

*Conditions.* Measurable real function of independent path-space coordinates, with bounded coordinate oscillations.

*Source.* McDiarmid (1989), On the method of bounded differences, Surveys in Combinatorics, pp.148–188, §3.
:::

:::proof "EXT-bounded-differences"
Use the independent-coordinate bounded-differences inequality with the squared oscillations summed over all bridge coordinates.
:::

:::theorem "EXT-cover-heat-kernel" (tags := "external_known") (lean := "BrownianWinding.liftedEndpointLaw_eq_density_from_grid")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "6"
      citation := "Proposition 2.1 proof, angular Brownian time change, p.6"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "7"
      citation := "Proposition 2.1 proof, lifted endpoint density (2.3), p.7"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*EXT-cover-heat-kernel.* q\_h(r,r′;θ)=exp(−(r²+r′²)/(2h))/(πh) ∫₀∞ cos(νθ)I\_ν(u)dν.

*Conditions.* Planar Brownian motion starts away from the observation point; t,r,r′\>0. The reference density uses r′ dr′ dθ.

*Source.* Stella Brassesco, A Note on Planar Brownian Motion, Ann. Probab. 20(3), 1498–1503 (1992), Theorem 1, equation (2.4), p.1499, DOI 10.1214/aop/1176989703. [Publisher or library record](https://projecteuclid.org/journals/annals-of-probability/volume-20/issue-3/A-Note-on-Planar-Brownian-Motion/10.1214/aop/1176989703.pdf).
:::

:::proof "EXT-cover-heat-kernel"
Apply the backward Fourier–Laplace test to Wiener paths on deterministic grids stopped in a radial annulus. Pass to the full path law and identify radial Fourier slices by matching the gamma-series Bessel integral. Fourier inversion gives the joint endpoint law with respect to polar area r′ dr′ dθ.
:::

:::theorem "EXT-yor-bridge-atom" (tags := "external_known") (lean := "BrownianWinding.External.yorBridgeAtom")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "6"
      citation := "Proposition 2.1, short-bridge winding atom (2.2), p.6"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*EXT-yor-bridge-atom.* For an arbitrary-endpoint planar Brownian bridge and k≠0, the winding atom equals exp(-u cos φ) times the difference of Yor's functions Φ\_u at θ−π and θ+π.

*Conditions.* Translate the observation point to zero. Duration h\>0, observation point off the segment between endpoints, and k∈ℤ nonzero.

*Source.* Marc Yor, Loi de l'indice du lacet Brownien, et distribution de Hartman-Watson, Z. Wahrscheinlichkeitstheorie verw. Gebiete 53 (1980), 71–95, Theorem (6.2), equations (5.3) and (6.4). [Publisher or library record](https://link.springer.com/content/pdf/10.1007/BF00531612.pdf#page=20).
:::

:::proof "EXT-yor-bridge-atom"
Disintegrate the lifted endpoint law at the bridge endpoint. At a nonzero winding level, evaluate the exterior-angle cosine transform with the Schläfli formula and divide by the planar heat density. Bridge atom continuity extends the equality to all endpoints off the closing chord.

Proof dependencies {uses "EXT-cover-heat-kernel"}[], {uses "EXT-bessel-dlmf"}[].
:::

:::theorem "EXT-wiener-coordinate-maximal" (tags := "external_known") (lean := "BrownianWinding.External.wiener_coordinate_sup_tail")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "11"
      citation := "Proof of Lemma 5.1, Gaussian range and increment bounds, p.11"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "12"
      citation := "Section 6, reflection-principle bridge exit bound (6.1), p.12"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "13"
      citation := "Section 7, Gaussian path radius tail for (7.3), p.13"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*EXT-wiener-coordinate-maximal.* For a standard real Wiener path on \[0,1\], the probability its absolute maximum is at least a is at most 2 exp(−a²/2). Apply this to either real coordinate of the standard planar path.

*Conditions.* Standard planar Wiener law on continuous paths, either coordinate, a≥0. The boundary a=0 is the trivial probability ≤1.

*Source.* Harry van Zanten, An Introduction to Stochastic Processes in Continuous Time, 2004, Theorem 2.4.3, p. 42. [Publisher or library record](https://public.econ.duke.edu/~get/browse/courses/883/Spr16/COURSE-MATERIALS/Z_Papers/sp_new.pdf#page=48).
:::

:::proof "EXT-wiener-coordinate-maximal"
Project the independent Gaussian increments to either standard planar coordinate. Apply the exponential Gaussian martingale on finite time grids and pass to the continuous supremum using a dense sequence of times.
:::


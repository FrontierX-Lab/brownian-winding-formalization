import Verso
import VersoManual
import VersoBlueprint
import BrownianWinding.BridgeEstimates
import BrownianWinding.BridgeKernel
import BrownianWinding.BridgeLaw
import BrownianWinding.External.BridgeDensity

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The winding law of one bridge" =>

:::definition "T-heat" (tags := "paper_new") (lean := "BrownianWinding.heatKernel")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "6"
      citation := "§1.4, p.6"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Planar heat kernel.* p\_s(a,b)=(2πs)⁻¹ exp(−|a−b|²/(2s)).

Paper reference §1.4, p.6.

*Conditions.* s\>0.
:::

:::proof "T-heat"
The density of a planar Gaussian increment has covariance s times the identity and normalization 1/(2πs).
:::

:::definition "T-kernel" (tags := "paper_new") (lean := "BrownianWinding.bridgeU, BrownianWinding.bridgePhi, BrownianWinding.bridgeCoefficient, BrownianWinding.windingKernel")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "6"
      citation := "§2, (2.1)–(2.2), p.6"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Parameters, winding kernel and coefficient.* u=|x−y||z−y|/h, φ=Arg((z−y)/(x−y)); c=e^(−u cos φ)K₀(u)/(2π²); Kθ(s)=(θ²−π²−s²)/\[(s²+(θ+π)²)(s²+(θ−π)²)\].

Paper reference §2, (2.1)–(2.2), p.6.

*Conditions.* h\>0, y off the closed endpoint segment; φ∈(−π,π), u\>0.

Statement dependencies {uses "T-path"}[].
:::

:::proof "T-kernel"
Write the two endpoint distances as r,r′ with normalized product rr′/h. The principal chord angle is in (−π,π) off the endpoint segment. Use the Bessel K₀ factor in c and the rational winding kernel at θ=2πk+φ.
:::

:::lemma_ "T-lifted-density" (tags := "external_known") (lean := "BrownianWinding.liftedEndpointLaw_eq_density")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "6"
      citation := "§2, (2.3), pp.6–7"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "7"
      citation := "§2, (2.3), pp.6–7"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Density on the polar covering space.* q\_h(r,r′;θ)=exp(−(r²+r′²)/(2h))/(πh) ∫₀∞ cos(νθ)I\_ν(u)dν.

Paper reference §2, (2.3), pp.6–7.

*Conditions.* r,r′,h\>0; θ real; density with respect to planar area in covering coordinates.

*Source.* Stella Brassesco, A Note on Planar Brownian Motion, Ann. Probab. 20(3), 1498–1503 (1992), Theorem 1, equation (2.4), p.1499, DOI 10.1214/aop/1176989703.

Statement dependencies {uses "T-heat"}[], {uses "T-path"}[].

Related reference {bpref "EXT-bessel-dlmf"}[].
:::

:::proof "T-lifted-density"
Use the lifted endpoint law for the actual planar Wiener path. The ordinary radial-angle measure has density r′ times q\_h, which is q\_h with respect to polar area r′ dr′ dθ.

Proof dependencies {uses "EXT-cover-heat-kernel"}[].
:::

:::proposition "T-prop-2.1" (tags := "paper_new") (lean := "BrownianWinding.bridgeWindingMass_eq_kernel")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "6"
      citation := "Proposition 2.1, §2, pp.6–7"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "7"
      citation := "Proposition 2.1, §2, pp.6–7"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Exact bridge winding law.* For a noncentral winding atom, put $`\theta=2\pi k+\phi`. The bridge formula is
$$`P_h^{x,z}(N_y=k)=2e^{-u\cos\phi}\int_0^\infty e^{-u\cosh s}K_\theta(s)\,ds.`

Paper reference Proposition 2.1, §2, pp.6–7.

*Conditions.* All k∈ℤ with k≠0; h\>0; y off endpoint segment.

Statement dependencies {uses "T-path"}[], {uses "T-winding"}[], {uses "T-kernel"}[].

Related references {bpref "T-lifted-density"}[], {bpref "EXT-bessel-dlmf"}[], {bpref "EXT-cover-heat-kernel"}[].
:::

:::proof "T-prop-2.1"
Apply the nonzero bridge atom identity at θ=2πk+φ. Subtract the two shifted Yor transforms to obtain the rational winding kernel and the stated heat-kernel factor.

Proof dependencies {uses "EXT-yor-bridge-atom"}[].
:::

:::lemma_ "T-kernel-bound" (tags := "paper_new") (lean := "BrownianWinding.windingKernel_bounds")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "7"
      citation := "§2, (2.8), p.7"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Elementary winding kernel estimates.* |Kθ(s)|≤C θ⁻² and |Kθ(s)−θ⁻²|≤C(1+s²)θ⁻⁴.

Paper reference §2, (2.8), p.7.

*Conditions.* Universal C; |θ|≥3π; s≥0.

Statement dependencies {uses "T-kernel"}[].
:::

:::proof "T-kernel-bound"
Compare both denominator factors with s²+θ² when |θ|≥3π. Subtract θ⁻² over a common denominator and bound the resulting polynomial by a constant times (1+s²)θ⁻⁴ after division.
:::

:::lemma_ "T-bessel-bound" (tags := "paper_new") (lean := "BrownianWinding.besselKZero_weighted_bound, BrownianWinding.exp_mul_besselKZero_le")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "7"
      citation := "§2, (2.9), pp.7–8"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "8"
      citation := "§2, (2.9), pp.7–8"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Weighted Bessel integral.* ∫₀∞ (1+s²)e^(−u cosh s)ds ≤ C(1+log₊²(1/u))K₀(u), and e^u K₀(u)≤C(1+log₊(1/u)).

Paper reference §2, (2.9), pp.7–8.

*Conditions.* Universal C, u\>0.

Statement dependencies {uses "T-kernel"}[].

Related references {bpref "EXT-bessel-dlmf"}[].
:::

:::proof "T-bessel-bound"
For small u split the integral at log(2/u) and use the double-exponential tail. Compare with the logarithmic lower bound on K₀. In the large-u range compare with a Gaussian integral, and use continuity and positivity for the intervening compact range.
:::

:::lemma_ "T-lem-2.2" (tags := "paper_new") (lean := "BrownianWinding.bridgeWindingMass_uniform_expansion")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "7"
      citation := "Lemma 2.2, (2.5)–(2.7), pp.7–8"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "8"
      citation := "Lemma 2.2, (2.5)–(2.7), pp.7–8"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Uniform asymptotic of a bridge atom.* Writing $`P=P_h^{x,z}(N_y=k)` and $`L=\log_+(1/u)`, the uniform shifted and unshifted bounds are
$$`\left|P-\frac{c}{(k+\phi/(2\pi))^2}\right|\le\frac{Cc(1+L^2)}{k^4},
\qquad\left|P-\frac{c}{k^2}\right|\le\frac{Cc}{k^2}\left(\frac1{|k|}+\frac{1+L^2}{k^2}\right).`
Also $`P\le Cc/k^2` and $`c\le C(1+L)`.

Paper reference Lemma 2.2, (2.5)–(2.7), pp.7–8.

*Conditions.* Universal C; all allowed h,x,z,y and |k|≥2.

Statement dependencies {uses "T-kernel"}[].
:::

:::proof "T-lem-2.2"
Insert the kernel approximation into the exact atom integral and apply the weighted Bessel bound. Compare θ with |k| and replace k+φ/(2π) by k for the unshifted estimate. The leading coefficient bound uses the separate analytic bound on exp(u)K₀(u).

Proof dependencies {uses "T-prop-2.1"}[], {uses "T-kernel-bound"}[], {uses "T-bessel-bound"}[].
:::


import Verso
import VersoManual
import VersoBlueprint
import BrownianWinding.AngularShift
import BrownianWinding.BridgeEstimates
import BrownianWinding.BridgeReflection
import BrownianWinding.SharpDiskLog

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The coefficient as an occupation density" =>

:::proposition "T-prop-3.1" (tags := "paper_new") (lean := "BrownianWinding.bridgeCoefficient_eq_occupation_density, BrownianWinding.integral_bridgeCoefficient")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "8"
      citation := "Proposition 3.1, (3.1)–(3.2), p.8"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Coefficient equals occupation density divided by 2π.* c(y)=(1/(2π))∫₀^h p\_s(x,y)p\_(h−s)(y,z)/p\_h(x,z)ds; ∫\_ℂ c dy=h/(2π).

Paper reference Proposition 3.1, (3.1)–(3.2), p.8.

*Conditions.* Pointwise off the endpoint segment, h\>0, x,z arbitrary; integral over the whole plane via null-set extension.

Statement dependencies {uses "T-heat"}[], {uses "T-kernel"}[].
:::

:::proof "T-prop-3.1"
Substitute v=s/(h−s) in the time integral, then put v=(r/r′) exp(t). The resulting integral over t is twice the K₀ integral with the correct endpoint factor. Heat-kernel composition gives the total coefficient mass.
:::

:::lemma_ "T-coefficient-weight" (tags := "paper_new") (lean := "BrownianWinding.bridgeCoefficient_endpoint_log_bound, BrownianWinding.integral_logPlus_ratio_on_set_sharp")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "8"
      citation := "§3, (3.3) and layer cake, p.8"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Logarithmic endpoint bound and disk rearrangement.* c(y)≤C\[1+log₊(√h/|y−x|)+log₊(√h/|y−z|)\]. For a\>0, ∫\_E log₊(a/|y−v|)dy≤(α/2)\[1+log₊(πa²/α)\].

Paper reference §3, (3.3) and layer cake, p.8.

*Conditions.* Universal C; E measurable finite area α, right side at α=0 by continuous extension; uniform v.

Statement dependencies {uses "T-kernel"}[].

Related references {bpref "T-lem-2.2"}[].
:::

:::proof "T-coefficient-weight"
Bound log₊ of the reciprocal endpoint-distance product by a sum of endpoint logarithms. For the set bound integrate the smaller of its area and the area of the appropriate level-set disk.

Proof dependencies {uses "T-bessel-bound"}[].
:::

:::lemma_ "T-lem-3.3" (tags := "paper_new") (lean := "BrownianWinding.bridgeCoefficient_small_set_bound, BrownianWinding.bridgeCoefficient_log_weighted_bound")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "8"
      citation := "Lemma 3.3, (3.4), p.8"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Small-set and weighted coefficient masses.* ∫\_E Σ\_i c\_i≤CTα\[1+log₊(πh/α)\]; ∫ c(y)\[1+log₊²(1/u)\]dy≤Ch.

Paper reference Lemma 3.3, (3.4), p.8.

*Conditions.* Uniform C, h\>0, arbitrary endpoints, common h for T bridges; zero at α=0.
:::

:::proof "T-lem-3.3"
Sum the small-set bound for the two endpoint logarithms across the T bridges. For the weighted mass scale to unit duration, split at u=1, and use the integrability of logarithmic powers around both endpoints.

Proof dependencies {uses "T-prop-3.1"}[], {uses "T-coefficient-weight"}[].
:::

:::lemma_ "T-mean-reflection" (tags := "paper_new") (lean := "BrownianWinding.increment_sector_iff_index, BrownianWinding.integral_coefficient_mul_endpointAngle_zero, BrownianWinding.integral_coefficient_mul_incrementShift")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "9"
      citation := "Proof of Proposition 1.4, p.9"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Angle shift and reflection.* For angular increments, k=n+1 if φ\<0 and k=n otherwise; k+φ/(2π)=n+ψ, ψ∈\[0,1). Reflection in endpoint line preserves c and gives ψ+ψ\*=1 a.e., yielding ∫cψ=1/(4π) and ∫cφ=0 at h=1.

Paper reference Proof of Proposition 1.4, p.9.

*Conditions.* Conditional on z≠0; signed n; null endpoint line removed for the reflection identity.

Statement dependencies {uses "T-winding"}[], {uses "T-sectors"}[].
:::

:::proof "T-mean-reflection"
Rewrite the selected index using the sign of the endpoint angle. Reflection through the chord line preserves the coefficient and flips that angle. The two reflected angular shifts add to one, and the closed-index shifts cancel.

Proof dependencies {uses "T-prop-3.1"}[].
:::


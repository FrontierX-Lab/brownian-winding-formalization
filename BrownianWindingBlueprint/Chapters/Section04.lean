import Verso
import VersoManual
import VersoBlueprint
import BrownianWinding.LocalJump

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "A local estimate for independent indices" =>

:::definition "T-atom-tail" (tags := "paper_new") (lean := "BrownianWinding.integerAtom, BrownianWinding.AtomTailBounds")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "9"
      citation := "§4, opening of Lemma 4.1, p.9"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Independent integer atom bounds.* For |k|≥2, pᵢ(k)≤C₀cᵢ/k² and |pᵢ(k)−cᵢ/k²|≤C₀cᵢ/k²(1/|k|+L²/k²), where each cᵢ∈\[0,C₀L\].

Paper reference §4, opening of Lemma 4.1, p.9.

*Conditions.* L≥1, masses at 0 and ±1 arbitrary; C\*=Σᵢcᵢ.
:::

:::proof "T-atom-tail"
Record the uniform k⁻² atom majorant and the difference from c\_i/k² for |k|≥2. The coefficients are nonnegative and at most C₀L. The three small integer atoms are kept unrestricted.
:::

:::lemma_ "T-jump-split" (tags := "paper_new") (lean := "BrownianWinding.oneBigJump_split_probability, BrownianWinding.oneBigJump_remainder_le")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "9"
      citation := "Proof of Lemma 4.1, pp.9–10"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "10"
      citation := "Proof of Lemma 4.1, pp.9–10"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Single large summand and exact-atom remainder.* On the exact-sum event, the Fᵢ=\{Σ\_(j≠i)|Xⱼ|≤|v|/4\} are disjoint. Complementary part contributes ≤C m³C\*²/|v|³ by conditioning on all but the large summand.

Paper reference Proof of Lemma 4.1, pp.9–10.

*Conditions.* |v|≥max(8m,8); independent integer laws and atom bounds; includes m=0.

Statement dependencies {uses "T-atom-tail"}[].
:::

:::proof "T-jump-split"
With H=|v|/4 divide the exact-sum event according to whether the sum of absolute values of all other coordinates is at most H. Dominant possibilities are disjoint. Otherwise some coordinate is at least |v|/m in modulus and a second one exceeds H/m. Condition on the other coordinates to retain one exact atom probability.
:::

:::lemma_ "T-lem-4.1" (tags := "paper_new") (lean := "BrownianWinding.oneBigJump")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "9"
      citation := "Lemma 4.1, (4.1), pp.9–10"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "10"
      citation := "Lemma 4.1, (4.1), pp.9–10"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*One big jump at a single atom.* |P(Σ Xᵢ=v)−C\*/v²|≤CC\*/v²\[(1+m+C\*log|v|+m³C\*)/|v|+L²/v²\].

Paper reference Lemma 4.1, (4.1), pp.9–10.

*Conditions.* |v|≥max(8m,8), C only depends on C₀, m=0 included.

Statement dependencies {uses "T-atom-tail"}[].
:::

:::proof "T-lem-4.1"
For the dominant summand, approximate its forced atom at v−S\_i and control the difference using the truncated first moment of S\_i. Control events outside the dominant regions by the exact-atom pair bound. Sum the contributions and reflect signs for negative v.

Proof dependencies {uses "T-jump-split"}[].
:::

:::corollary "T-cor-4.3" (tags := "paper_new") (lean := "BrownianWinding.oneBigJumpAtLogScale")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "10"
      citation := "Corollary 4.3, (4.2), p.10"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Logarithmic-scale pointwise probability.* C\*=O(log⁴ n) and |P(Σ Xᵢ=v)−C\*/n²|≤C C\* b\_n/n².

Paper reference Corollary 4.3, (4.2), p.10.

*Conditions.* n→∞ with m≤C log³n, L≤C log n and distance from v to one of ±n ≤ C log²n+1; includes C\*=0.

Statement dependencies {uses "T-rate"}[].
:::

:::proof "T-cor-4.3"
Insert the logarithmic bounds for the number of terms, the coefficient sum and L into (4.1). Expand v⁻² around n⁻² using the given target shift.

Proof dependencies {uses "T-lem-4.1"}[].
:::


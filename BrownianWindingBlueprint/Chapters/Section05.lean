import Verso
import VersoManual
import VersoBlueprint
import BrownianWinding.GaussianAngle
import BrownianWinding.LoopHalfComparison
import BrownianWinding.Mesh
import BrownianWinding.MeshTubeVolume
import BrownianWinding.MeshRangeIncrements
import BrownianWinding.MeshEstimates

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Fine mesh geometry" =>

:::definition "T-mesh" (tags := "paper_new") (lean := "BrownianWinding.meshSize, BrownianWinding.meshPolygon, BrownianWinding.polygonTube, BrownianWinding.GoodMesh")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "10"
      citation := "§5, (5.1), p.10"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Mesh, polygon, tube and confinement disks.* T=2⌈n¹⁰/2⌉, h=1/T, R=√(κlog n), ρ=R√h, ε=n⁻⁴⁰, zᵢ=W\_(ih); Γ is polygon with return chord; tube is its closed ε-neighborhood; Dᵢ=B(zᵢ,ρ).

Paper reference §5, (5.1), p.10.

*Conditions.* n≥3; κ chosen for failure exponent β\>0; T even.

Statement dependencies {uses "T-path"}[], {uses "T-winding"}[].
:::

:::proof "T-mesh"
Subdivide into the stated even number of equal cells. Form the polygon and the tube about it and its closing chord, then center the disk of each bridge at its left vertex. Record the five good-configuration bounds.
:::

:::lemma_ "T-mesh-potential" (tags := "paper_new") (lean := "BrownianWinding.walkPotential_exponential_tail, BrownianWinding.gaussianWalk_potential_bounds")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "11"
      citation := "§5, (5.3), p.11"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Gaussian walk potentials.* The walk potentials of a disk of radius $`b\ge1` and of $`f_0(x)=\min(1,|x|^{-2})` are bounded uniformly by $`O(b^2\log(T+2))` and $`O(\log^2(T+2))`, respectively.
For any admissible test $`f` of potential at most $`U`,
$$`P_x\!\left(\sum_{j<T}f(S_j)>2Ua\right)\le 2e^{-a}.`

Paper reference §5, (5.3), p.11.

*Conditions.* Standard planar Gaussian walk, including time zero, 0≤f≤1, a≥0.

Statement dependencies {uses "T-mesh"}[].
:::

:::proof "T-mesh-potential"
Order time indices in the moments, including repeated times, to apply the discrete Kac bound. Sum the exponential series and apply Markov. Use the planar Gaussian density for disk occupation and layer cake for the truncated inverse-square functional.

Proof dependencies {uses "EXT-kac-moments"}[].
:::

:::lemma_ "T-mesh-overlap" (tags := "paper_new") (lean := "BrownianWinding.meshOverlapProbability, BrownianWinding.meshOverlapProbability_uniform")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "11"
      citation := "§5, Overlap, p.11"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "12"
      citation := "§5, Overlap, p.11"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Uniform disk overlap.* sup\_y #\{i:y∈Dᵢ\}≤Cβ(log n)³ with failure probability ≤Cβ n^(−β).

Paper reference §5, Overlap, p.11.

*Conditions.* Uniform y after deterministic net of mesh ε/4; motion first, loop via half-path comparison.

Statement dependencies {uses "T-mesh"}[].
:::

:::proof "T-mesh-overlap"
Use a deterministic translated lattice that excludes zero and has spacing ε/4. On the range bound, a disk containing y contributes to a disk of radius 2ρ about its nearest lattice point. Apply the rescaled disk-occupation tail and a union bound, then transfer the loop halves.

Proof dependencies {uses "T-mesh-potential"}[], {uses "T-loop-half-comparison"}[], {uses "T-mesh-range-increments"}[].
:::

:::lemma_ "T-mesh-winding" (tags := "paper_new") (lean := "BrownianWinding.gaussianAngle_secondMoment, BrownianWinding.wiener_angularIncrement_condExp_bounds, BrownianWinding.sampledWienerAngle_freedman, BrownianWinding.sampledWiener_inverseSquare_cap_tail, BrownianWinding.sampledWiener_angleTail_polynomial, BrownianWinding.meshPolygonPrincipalAngleSum_eq_half_diff, BrownianWinding.meshPolygonPrincipalAngleSum_loop_tail, BrownianWinding.meshPolygon_abs_index_le_of_grid_angle_bounds_off_trace, BrownianWinding.meshWindingProbability")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "11"
      citation := "§5, (5.4) and Polygon winding, p.11"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "12"
      citation := "§5, (5.4) and Polygon winding, p.11"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Uniform polygon winding off the tube.* Predictable angle variance ≤C min(1,h/|zᵢ−y|²); sup\_(y∉tube)|n\_Γ(y)|≤Cβ(log n)² with failure probability ≤Cβ n^(−β).

Paper reference §5, (5.4) and Polygon winding, p.11.

*Conditions.* Motion angles are martingale differences; first prove on deterministic lattice, add return chord and extend off tube.

Statement dependencies {uses "T-mesh"}[].
:::

:::proof "T-mesh-winding"
For motion, reflect each Gaussian increment in the line through the observation point to give the principal angle conditional mean zero. The inverse-square potential controls the sum of predictable variances. Apply the two-sided Freedman bound, transfer to the forward and reversed halves for the loop and take a union bound on the range-limited lattice. Sum polygon edge angles and add the closing chord. The index is constant on balls that avoid the polygon and chord, so the lattice bound extends off the tube.

Proof dependencies {uses "T-mesh-potential"}[], {uses "EXT-freedman"}[], {uses "T-loop-half-comparison"}[], {uses "T-mesh-range-increments"}[], {uses "T-index-sum"}[].
:::

:::lemma_ "T-lem-5.1" (tags := "paper_new") (lean := "BrownianWinding.goodMeshProbability")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "10"
      citation := "Lemma 5.1, (5.2), pp.10–12"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "11"
      citation := "Lemma 5.1, (5.2), pp.10–12"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "12"
      citation := "Lemma 5.1, (5.2), pp.10–12"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Vertex-measurable good mesh.* The good-vertex event satisfies $`P(G_n^c)\le C_\beta n^{-\beta}`. On $`G_n`, the vertex and increment bounds are $`R` and $`\rho/2`; the uniform overlap and off-tube winding bounds are $`C_\beta(\log n)^3` and $`C_\beta(\log n)^2`.
The tube area satisfies
$$`\alpha\le 2\epsilon(R\sqrt T/2+R)+\pi(T+1)\epsilon^2
   =O_\beta(n^{-35}\sqrt{\log n}).`

Paper reference Lemma 5.1, (5.2), pp.10–12.

*Conditions.* β\>0, n≥3, motion or loop; G\_n depends on vertices; all spatial bounds uniform.

Statement dependencies {uses "T-mesh"}[].
:::

:::proof "T-lem-5.1"
Intersect the vertex-measurable good events for range, increments, disk overlaps and polygon winding. On them bound the area of the tube by the sum of the elementary segment bounds. Use two half-path comparisons for the loop together with the union bound.

Proof dependencies {uses "T-mesh-overlap"}[], {uses "T-mesh-winding"}[], {uses "T-mesh-range-increments"}[], {uses "T-mesh-tube-volume"}[].
:::

:::lemma_ "T-loop-half-comparison" (tags := "paper_new") (lean := "BrownianWinding.halfLoopLikelihood_eq_heatKernel_ratio, BrownianWinding.unitLoop_bothHalves_eq_withDensity, BrownianWinding.unitLoop_bothHalves_le_twice_wiener")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "11"
      citation := "§5, pp.11–12, The loop"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "12"
      citation := "§5, pp.11–12, The loop"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Half-path domination for the unit loop.* The first half of the rooted Brownian loop has density p\_\{1/2\}(W\_\{1/2\},0)/p\_1(0,0)=2 exp(−|W\_\{1/2\}|²) with respect to motion on \[0,1/2\]. By reversal, the second half read backwards has the same bound by two.

Paper reference §5, pp.11–12, The loop.

*Conditions.* Unit duration and endpoints 0. No independence of the two halves is required.

Statement dependencies {uses "T-path"}[], {uses "T-heat"}[].
:::

:::proof "T-loop-half-comparison"
Factor the finite-dimensional Gaussian bridge densities at time 1/2. The remaining terminal factor relative to motion is 2 exp(−|W\_\{1/2\}|²) and hence at most two. Use reversal for the second half.
:::

:::lemma_ "T-mesh-range-increments" (tags := "paper_new") (lean := "BrownianWinding.meshRangeIncrementsProbability, BrownianWinding.measurableSet_meshRangeIncrementEvent")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "11"
      citation := "§5, p.11, Range and increments"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "12"
      citation := "§5, p.11, Range and increments"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Gaussian mesh range and increment bounds.* For κ sufficiently large in terms of β\>0, the vertex events max\_i |z\_i|≤R and max\_i |z\_\{i+1\}−z\_i|≤ρ/2 fail with total probability at most C\_β n^(−β).

Paper reference §5, p.11, Range and increments.

*Conditions.* Motion and loop. n≥3, with κ, C\_β independent of n.

Statement dependencies {uses "T-mesh"}[].
:::

:::proof "T-mesh-range-increments"
Use the exact endpoint increment Gaussian tail and a union bound over T steps. The vertex range is bounded by the continuous motion supremum. The two loop halves each inherit these bounds by density domination. The Lean proof bounds the loop by its endpoint-subtracted Wiener representation.

Proof dependencies {uses "EXT-wiener-coordinate-maximal"}[], {uses "T-loop-half-comparison"}[].
:::

:::lemma_ "T-mesh-tube-volume" (tags := "paper_new") (lean := "BrownianWinding.polygonLength_le_of_vertex_bounds, BrownianWinding.polygonTube_bounds_of_vertex_bounds")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "11"
      citation := "§5, p.11, Range and increments; §6, (6.7), p.13"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "12"
      citation := "§5, p.11, Range and increments; §6, (6.7), p.13"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "13"
      citation := "§5, p.11, Range and increments; §6, (6.7), p.13"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Polygon length and tube area.* On the range and increment bounds, the closed polygon has length at most R√T/2+R. Its closed ε-neighbourhood has area α≤2ε(R√T/2+R)+π(T+1)ε².

Paper reference §5, p.11, Range and increments; §6, (6.7), p.13.

*Conditions.* The initial vertex is zero. The deterministic estimate uses the T cells and the closing segment. The mesh powers give α=O\_β(n^(−35)√log n).

Statement dependencies {uses "T-mesh"}[].
:::

:::proof "T-mesh-tube-volume"
The mesh segment length sum is at most Tρ/2 and the closing segment has length at most R. The ε-neighbourhood of a segment of length ℓ has area at most 2εℓ+πε². Sum these bounds and substitute the mesh powers.
:::


import Verso
import VersoManual
import VersoBlueprint
import BrownianWinding.MainResult
import BrownianWinding.CanonicalPaperResults
import BrownianWinding.Paths
import BrownianWinding.WernerConvention

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Winding conventions and main results" =>

:::source_document "paper"
%%%
title := "Points around which planar Brownian motion winds n times: almost sure asymptotics at a single level"
kind := .pdf
pdf := "source/paper.pdf"
%%%
:::

:::definition "T-path" (tags := "paper_new") (lean := "BrownianWinding.PlanarPath, BrownianWinding.IsPlanarWienerLaw, BrownianWinding.bridgeLaw")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "3"
      citation := "§1.1–1.2, pp.3–4; §2, p.6"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "4"
      citation := "§1.1–1.2, pp.3–4; §2, p.6"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "6"
      citation := "§1.1–1.2, pp.3–4; §2, p.6"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Path and laws.* Continuous planar paths. Standard planar Brownian motion from 0; Brownian bridge from x to z of duration h and unit loop from 0 to 0.

Paper reference §1.1–1.2, pp.3–4; §2, p.6.

*Conditions.* Variance t per coordinate at time t; h\>0; positive time rescaling is for each fixed t.
:::

:::proof "T-path"
Work with a continuous planar path on a normalized unit interval. The Wiener law starts at zero and has independent planar Gaussian increments. A bridge of duration h is the pinned residual scaled by √h with endpoint interpolation added.
:::

:::definition "T-winding" (tags := "paper_new") (lean := "BrownianWinding.angularIncrement, BrownianWinding.chordClosedIndex")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "3"
      citation := "§1.1–1.2, p.3; §2, p.6"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "6"
      citation := "§1.1–1.2, p.3; §2, p.6"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Angular increment and chord-closed index.* For y off the path, take the net change of its continuous lifted argument. Off the path and return chord, take the integer degree of the path followed by that chord.

Paper reference §1.1–1.2, p.3; §2, p.6.

*Conditions.* Counterclockwise sign; angle in radians; closed-loop degree is angular increment/(2π).

Statement dependencies {uses "T-path"}[].
:::

:::proof "T-winding"
Lift the translated path through the exponential covering. The difference between the lifted angle and the forward-chord principal angle is an integer multiple of 2π. The actual closing chord subtracts that principal angle.
:::

:::definition "T-sectors" (tags := "paper_new") (lean := "BrownianWinding.sector, BrownianWinding.sectorArea, BrownianWinding.cumulativeArea")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "3"
      citation := "§1.2, pp.3–5; Remark 1.2"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "4"
      citation := "§1.2, pp.3–5; Remark 1.2"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "5"
      citation := "§1.2, pp.3–5; Remark 1.2"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Winding sectors, areas and cumulative area.* Sᶿ\_n=\{y:2πn≤θ\_y\<2π(n+1)\}; S\_n=\{y:n\_W(y)=n\}; A\_n=Leb(S^⋆\_n); D\_N=Leb\{y:n\_W(y)≥N\}. Werner initializes the lift with angle in \[0,2π).

Paper reference §1.2, pp.3–5; Remark 1.2.

*Conditions.* Integers n, natural N; exclude trace/chord as applicable; planar Lebesgue measure.

Statement dependencies {uses "T-winding"}[].
:::

:::proof "T-sectors"
Define the closed-index sector and the angular-increment sector off the relevant path and chord. For Werner’s normalization add the lifted initial argument in \[0,2π) before testing membership. The cumulative area is a countable disjoint union of the closed-index sectors at and above N.
:::

:::definition "T-occupation" (tags := "paper_new") (lean := "BrownianWinding.sectorMeasure, BrownianWinding.occupationMeasure")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "4"
      citation := "§1.2, pp.4–5"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "5"
      citation := "§1.2, pp.4–5"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Sector and occupation measures.* μ\_n=2πn² 1\_\{S^⋆\_n\}dy; ν\_W(f)=∫ f(W\_s)ds over the path duration.

Paper reference §1.2, pp.4–5.

*Conditions.* Use all sector conventions in the corresponding results.

Statement dependencies {uses "T-path"}[], {uses "T-sectors"}[].
:::

:::proof "T-occupation"
Restrict planar Lebesgue measure to the chosen sector and multiply by 2πn². The occupation measure is the pushforward of ordinary time measure under the path.
:::

:::definition "T-rate" (tags := "paper_new") (lean := "BrownianWinding.sectorRate, BrownianWinding.IsAlmostSureSectorBound")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "3"
      citation := "§1.2, p.3"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "4"
      citation := "§1.2, p.3"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Rate and random big-O.* b\_n=(log n)^13/n. O\_ω(b\_|n|) means a finite path-dependent eventual bound on the normalized error.

Paper reference §1.2, p.3.

*Conditions.* n≥3 for the rate; |n|→∞ includes both signs.
:::

:::proof "T-rate"
Take b\_n=(log n)^13/n. For the pathwise assertion, bound the error by an almost-sure finite constant times b\_|n| beyond a finite signed-index cutoff.
:::

:::proposition "T-prop-1.4" (tags := "paper_new") (lean := "BrownianWinding.motionSectorMeans, BrownianWinding.wienerMotionSectorMeans")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "4"
      citation := "Proposition 1.4, (1.3), pp.4,9"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "9"
      citation := "Proposition 1.4, (1.3), pp.4,9"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Motion sector means.* For the motion, the angular-increment and chord-sector means satisfy
$$`\mathbb E[2\pi n^2\operatorname{Leb}(S_n^\theta)]=1-\frac1n+O(n^{-2}),\qquad
\mathbb E[2\pi n^2\operatorname{Leb}(S_n)]=1+O(n^{-2}).`
For $`p\ge1`, the $`L^p` angular error is at least $`|n|^{-1}-C_p n^{-2}`.

Paper reference Proposition 1.4, (1.3), pp.4,9.

*Conditions.* Signed |n|≥3; constants uniform in n; use the distinct angular and chord conventions.

Statement dependencies {uses "T-path"}[], {uses "T-sectors"}[].
:::

:::proof "T-prop-1.4"
Condition on the terminal point. Apply the shifted bridge atom expansion and integrate its logarithmically weighted error uniformly in the endpoint. Chord-line reflection averages the normalized angular shift to a half and the normalized closed-index shift to zero. The absolute expectation bounds the Lᵖ norm below when p≥1.

Proof dependencies {uses "T-lem-2.2"}[], {uses "T-lem-3.3"}[], {uses "T-mean-reflection"}[].
:::

:::theorem "T-thm-1.1" (tags := "paper_new") (lean := "BrownianWinding.singleLevelAsymptotics, BrownianWinding.wienerSingleLevelAsymptotics")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "4"
      citation := "Theorem 1.1, (1.1), pp.4,13"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "13"
      citation := "Theorem 1.1, (1.1), pp.4,13"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Single-sector asymptotics.* For every $`p>0` and signed level $`|n|\ge 3`, the sector area satisfies
$$`\bigl\|2\pi n^2 A_n-1\bigr\|_p\le C_p b_{|n|}.`
Almost surely $`2\pi n^2 A_n-1=O_\omega(b_{|n|})`. For motion of any fixed duration $`t>0`, replace $`1` by $`t` and use the same rates.

Paper reference Theorem 1.1, (1.1), pp.4,13.

*Conditions.* Every signed |n|≥3 and every real p\>0, with the Lp quasi-norm for p\<1. Motion, the unit loop, all three sector conventions via Remark 1.2. For each fixed positive motion duration, the random eventual bound and full-probability event may depend on that duration.

Statement dependencies {uses "T-path"}[], {uses "T-sectors"}[], {uses "T-rate"}[].
:::

:::proof "T-thm-1.1"
Use the original-law polynomial tail with β\>1 for Borel–Cantelli. Split the p-th moment on the good and bad events and bound the bad part by Cauchy–Schwarz and the coarse 2p moment. Use monotonicity of probability-space norms for p\<1. Brownian scaling handles every fixed duration. The tail inherits the registered {bpref "EXT-yor-bridge-atom"}[] through the conditional mean.

Proof dependencies {uses "T-tail"}[], {uses "T-area-bound"}[], {uses "T-borel-cantelli"}[].
:::

:::lemma_ "T-remark-1.2" (tags := "paper_new") (lean := "BrownianWinding.wernerSector_target, BrownianWinding.wernerConventionAsymptotics, BrownianWinding.wienerWernerConventionAsymptotics")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "4"
      citation := "Remark 1.2, p.4; used §§6,8"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "12"
      citation := "Remark 1.2, p.4; used §§6,8"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "14"
      citation := "Remark 1.2, p.4; used §§6,8"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Werner's initial-angle convention.* Closed index on Werner's sector is an endpoint-determined member of \{n−1,n,n+1\}; Theorems 1.1 and 1.6 extend to those sectors.

Paper reference Remark 1.2, p.4; used §§6,8.

*Conditions.* Initial angle in \[0,2π); off path/return chord; no corresponding Proposition 1.4 mean claimed.

Statement dependencies {uses "T-sectors"}[].
:::

:::proof "T-remark-1.2"
The known starting angle changes only the target integer. It remains an endpoint-determined element of \{n−1,n,n+1\}. Apply the shared argument for Theorems 1.1 and 1.6 with that target. The target-index helpers by themselves do not encode the full extension.

Proof dependencies {uses "T-index-sum"}[], {uses "T-thm-1.1"}[], {uses "T-thm-1.6"}[].
:::

:::corollary "T-cor-1.3" (tags := "paper_new") (lean := "BrownianWinding.loopSectorMoments, BrownianWinding.wienerLoopSectorMoments")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "4"
      citation := "Corollary 1.3, (1.2), pp.4,14"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "14"
      citation := "Corollary 1.3, (1.2), pp.4,14"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Moments of loop sectors.* For the unit loop, as $`|n|\to\infty`,
$$`|n|^{2p}\,\mathbb E[A_n^p]\longrightarrow (2\pi)^{-p}\qquad(p>0).`
Its second moment has a nonnegative remainder
$$`0\le n^4\mathbb E[A_n^2]-\frac{1}{4\pi^2}
=O\!\left(\frac{(\log |n|)^{26}}{n^2}\right).`

Paper reference Corollary 1.3, (1.2), pp.4,14.

*Conditions.* Loop only, p\>0, |n|→∞.

Statement dependencies {uses "T-path"}[], {uses "T-sectors"}[], {uses "T-rate"}[].
:::

:::proof "T-cor-1.3"
Apply the Lᵖ limit for p≥1. For smaller p use the p-Hölder estimate for nonnegative powers. The exact loop mean centers the second-moment identity, so the nonnegative excess is the square of the L² error up to normalization.

Proof dependencies {uses "T-thm-1.1"}[], {uses "EXT-loop-mean"}[].
:::

:::corollary "T-cor-1.5" (tags := "paper_new") (lean := "BrownianWinding.cumulativeAsymptotics, BrownianWinding.wienerCumulativeAsymptotics")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "4"
      citation := "Corollary 1.5, pp.4,14"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "14"
      citation := "Corollary 1.5, pp.4,14"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Cumulative-area rates and mean.* For the cumulative chord-sector area $`D_N` of motion and loop,
$$`\|2\pi N D_N-1\|_p\le C_p b_N\ (p>0),\qquad 2\pi N D_N-1=O_\omega(b_N).`
The mean is $`\mathbb E[2\pi N D_N]=1+1/(2N)+O(N^{-2})` and gives an $`L^p` lower bound $`1/(2N)-C_p/N^2` for $`p\ge1`.

Paper reference Corollary 1.5, pp.4,14.

*Conditions.* N≥3 natural; motion or loop, chord-closed winding; p\<1 uses quasi-norm.

Statement dependencies {uses "T-path"}[], {uses "T-sectors"}[], {uses "T-rate"}[].
:::

:::proof "T-cor-1.5"
Sum the chord-sector areas over k≥N. Minkowski and weighted reciprocal series estimates give the moment bounds, and the same series bounds apply pathwise. For the mean, combine the single-level mean with the second-order expansion of the reciprocal-square tail. The mean error bounds the Lᵖ norm from below for p≥1.

Proof dependencies {uses "T-thm-1.1"}[], {uses "T-prop-1.4"}[], {uses "T-series-tail"}[], {uses "EXT-loop-mean"}[].
:::

:::theorem "T-thm-1.6" (tags := "paper_new") (lean := "BrownianWinding.singleSectorOccupation, BrownianWinding.wienerSingleSectorOccupation")
%%%
source := {
  document := "paper"
  spans := #[
    {
      page := "5"
      citation := "Theorem 1.6, pp.5,14"
      pdf := some { path := "source/paper.pdf" }
    },
    {
      page := "14"
      citation := "Theorem 1.6, pp.5,14"
      pdf := some { path := "source/paper.pdf" }
    },
  ]
}
%%%

*Single-sector weak convergence and quantitative test bounds.* Almost surely the single-sector measures converge weakly to the occupation measure as $`|n|\to\infty`.
For each fixed bounded Lipschitz function $`f`, the signed error
$$`\mu_n(f)-\nu_W(f)`
is $`O_\omega(b_{|n|})` and is $`O_{f,p}(b_{|n|})` in $`L^p` for every $`p>0`.

Paper reference Theorem 1.6, pp.5,14.

*Conditions.* Weak convergence on one a.s. event; quantitative a.s. bound for each fixed f; motion at each fixed t\>0 with occupation through time t. The theorem includes the three sector conventions through Remark 1.2.

Statement dependencies {uses "T-occupation"}[], {uses "T-rate"}[].

Related references {bpref "T-thm-1.1"}[].
:::

:::proof "T-thm-1.6"
Use the weighted tail and coarse moments for all fixed bounded Lipschitz tests. The constant test $`1` supplies an eventual upper bound on total mass. For each closed disk of integer radius, intersect the full-probability events of a countable family of bounded Lipschitz tests dense in the uniform norm on that disk. Each path has a disk containing its occupation and every sufficiently high sector. Uniform approximation and the mass bound give convergence for all bounded continuous tests on one event. Rescale area, time, and the spatial arguments of the tests for each fixed duration. The weighted tail inherits the registered {bpref "EXT-yor-bridge-atom"}[].

Proof dependencies {uses "T-weighted-tail"}[], {uses "T-area-bound"}[], {uses "T-borel-cantelli"}[].
:::


# 外部数学输入

## `EXT-bessel-dlmf`

Integral formula for I_ν and K_ν for positive real argument, and defining series of I_ν.

Positive argument, real ν≥0 for I_ν; ν=0 for K_ν.

NIST DLMF §§10.25, 10.32, equations 10.25.2, 10.32.4 and 10.32.9.

状态 `verified`。Lean 声明 `BrownianWinding.besselRepresentations`。

下游 `EXT-yor-bridge-atom`, `T-bessel-bound`。

The Gamma series and Schläfli representation of Iν, and the order-zero integral for K₀, match the three formulas in the positive-real scope used in the paper.

## `EXT-loop-mean`

Unit planar Brownian loop area of cyclic winding n≠0 has exact mean 1/(2πn²).

Unit rooted planar Brownian bridge from 0 to 0 and n∈ℤ≠0.

Garban and Trujillo Ferreras (2006), The expected area of the filled planar Brownian loop is π/5, Theorem 5.1.

状态 `verified`。Lean 声明 `BrownianWinding.loopChordSectorArea_mean`。

下游 `T-cor-1.3`, `T-cor-1.5`。

Radial integration of the proved Yor formula yields the exact mean for every nonzero signed index.

## `EXT-kac-moments`

Kac moment bound for nonnegative additive functionals of a Markov process.

For the discrete finite-horizon application, include repeated indices by the time-zero term; prove the discrete ordered-index inequality.

Fitzsimmons and Pitman (1999), Kac's moment formula and the Feynman–Kac formula for additive functionals of a Markov process, equations (1)–(4), pp.118–121.

状态 `verified`。Lean 声明 `BrownianWinding.gaussianWalk_kac_moment_bound`。

下游 `T-mesh-potential`。

The factorial moment bound is proved for the finite standard planar Gaussian walk and its shorter horizons, including repeated observation indices.

## `EXT-freedman`

Exponential tail of bounded-increment martingales on the event of bounded predictable quadratic variation.

Bounded increments and predictable variance; derive the precise restricted range and constants appearing in §5.

Freedman (1975), On Tail Probabilities for Martingales, Theorem (1.6) and exponential-supermartingale Lemma (1.3).

状态 `verified`。Lean 声明 `BrownianWinding.measure_abs_sum_le_freedman`。

下游 `T-mesh-winding`。

The exact proof used in the paper passed the complete native audit.

## `EXT-bounded-differences`

Independent bounded-differences inequality with exponent −2a²/Σ cᵢ².

A bounded measurable real test of finitely many independent coordinates, with coordinatewise oscillation bounds.

McDiarmid (1989), On the method of bounded differences, Surveys in Combinatorics, pp.148–188, §3.

状态 `verified`。Lean 声明 `BrownianWinding.finite_boundedDifferences`。

下游 `T-concentration`, `T-weighted-concentration`。

The exact proof used in the paper passed the complete native audit.

## `EXT-cover-heat-kernel`

q_h(r,r′;θ)=exp(−(r²+r′²)/(2h))/(πh) ∫₀∞ cos(νθ)I_ν(u)dν.

Planar Brownian motion starts away from the observation point; t,r,r′>0. The reference density uses r′ dr′ dθ.

Stella Brassesco, A Note on Planar Brownian Motion, Ann. Probab. 20(3), 1498–1503 (1992), Theorem 1, equation (2.4), p.1499, DOI 10.1214/aop/1176989703.

状态 `verified`。Lean 声明 `BrownianWinding.liftedEndpointLaw_eq_density_from_grid`。

下游 `T-lifted-density`, `EXT-yor-bridge-atom`。

The stopped Gaussian-grid Laplace–Fourier proof gives the joint radius and lifted-angle density with reference r′ dr′ dθ, through the original public density statement.

## `EXT-yor-bridge-atom`

For an arbitrary-endpoint planar Brownian bridge and k≠0, the winding atom equals exp(-u cos φ) times the difference of Yor's functions Φ_u at θ−π and θ+π.

Translate the observation point to zero. Duration h>0, observation point off the segment between endpoints, and k∈ℤ nonzero.

Marc Yor, Loi de l'indice du lacet Brownien, et distribution de Hartman-Watson, Z. Wahrscheinlichkeitstheorie verw. Gebiete 53 (1980), 71–95, Theorem (6.2), equations (5.3) and (6.4).

状态 `verified`。Lean 声明 `BrownianWinding.External.yorBridgeAtom`。

下游 `T-prop-2.1`, `T-lem-2.2`, `EXT-loop-mean`。

Terminal bridge disintegration, polar branches, continuities, and the exact lifted density identify the atom at every endpoint off the chord.

## `EXT-wiener-coordinate-maximal`

For a standard real Wiener path on [0,1], the probability its absolute maximum is at least a is at most 2 exp(−a²/2). Apply this to either real coordinate of the standard planar path.

Standard planar Wiener law on continuous paths, either coordinate, a≥0. The boundary a=0 is the trivial probability ≤1.

Harry van Zanten, An Introduction to Stochastic Processes in Continuous Time, 2004, Theorem 2.4.3, p. 42.

状态 `verified`。Lean 声明 `BrownianWinding.External.wiener_coordinate_sup_tail`。

下游 `T-mesh-range-increments`, `T-confinement`, `T-area-bound`。

The exact proof used in the paper passed the complete native audit.

## 历史路线

原论文的 skew-product 引用和早期登记保存在 [`audit/historical-external-inputs.json`](audit/historical-external-inputs.json)。

# Lean 声明映射

下表包括主声明与辅助声明。Blueprint 关联表达目标陈述的主声明。

| Label | Lean 声明 | 说明 |
| --- | --- | --- |
| `T-path` | `BrownianWinding.PlanarPath` | Normalized time parameter and continuous paths. |
| `T-path` | `BrownianWinding.IsPlanarWienerLaw` | Defines standard planar Brownian finite increments on the canonical path space. |
| `T-path` | `BrownianWinding.bridgeLaw` | Endpoint-pinned pushforward. Its use in terminal disintegration is verified in the actual Wiener law. |
| `T-winding` | `BrownianWinding.logLift` | Lift through the exponential covering. |
| `T-winding` | `BrownianWinding.angularIncrement_eq_arg_add_index` | Identifies the lifted angular increment with the chord angle plus integer turns. |
| `T-winding` | `BrownianWinding.angularIncrement` | Imaginary increment of the lift through the exponential covering. |
| `T-winding` | `BrownianWinding.chordClosedIndex` | The integer-turn identity is proved by the periods of the exponential. |
| `T-sectors` | `BrownianWinding.sector` | Half-open angle, chord, and Werner conventions. |
| `T-sectors` | `BrownianWinding.cumulativeArea` | Area of the chord-sector upper set. |
| `T-occupation` | `BrownianWinding.sectorMeasure` | Lebesgue restriction with the paper's exact normalization. |
| `T-occupation` | `BrownianWinding.occupationMeasure` | Time-length measure pushed along the path. |
| `T-rate` | `BrownianWinding.sectorRate` | Paper's logarithmic rate. |
| `T-rate` | `BrownianWinding.IsAlmostSureSectorBound` | Two-sided almost-sure eventual bound. |
| `T-prop-1.4` | `BrownianWinding.reciprocalSquare_shift_error` | Uniform signed Taylor estimate; helper for p.9. |
| `T-series-tail` | `BrownianWinding.tsum_inverseFourth_shift_le` | Error series bound for midpoint telescoping. |
| `T-series-tail` | `BrownianWinding.inverseSquareTail_scaled_error` | Sharp reciprocal-square tail. |
| `T-series-tail` | `BrownianWinding.logPowerCubicTail_bound` | Uniform log-power cubic tail and summability for every N ≥ 3. |
| `T-cor-1.5` | `BrownianWinding.cumulative_mean_error_of_level_mean_error` | A generic proof of the mean transfer from per-level fourth-order errors. |
| `T-mean-reflection` | `BrownianWinding.normalizedIncrementShift_mem` | The angle shift belongs to the half-open unit interval. |
| `T-mean-reflection` | `BrownianWinding.normalizedIncrementShift_reflect` | Opposite nonzero normalized angles give shifts summing to one. |
| `T-mean-reflection` | `BrownianWinding.increment_sector_iff_index` | Arithmetic selection of winding index from the half-open interval. |
| `T-mean-reflection` | `BrownianWinding.increment_sector_index_abs_ge_two` | Absolute index remains at least two at the stated signed levels. |
| `T-mean-reflection` | `BrownianWinding.volume_chordLine_zero` | The reflection axis is a planar Lebesgue null set. |
| `T-mean-reflection` | `BrownianWinding.normalizedEndpointAngle_reflect` | Actual reflection reverses the endpoint angle off its axis. |
| `T-mean-reflection` | `BrownianWinding.integral_weight_mul_endpointAngle_zero` | Reflection cancellation for an invariant weight. |
| `T-mean-reflection` | `BrownianWinding.integral_weight_mul_incrementShift` | Exact symmetry of the angular increment shift for an invariant weight. |
| `T-cor-1.5` | `BrownianWinding.cumulativeSector_eq_iUnion_chord` | Cumulative set is a union of individual closed-index sectors. |
| `T-cor-1.5` | `BrownianWinding.cumulativeArea_eq_tsum_sectorArea` | Area equality for measurable disjoint sectors of finite total area. |
| `T-cor-1.5` | `BrownianWinding.cumulativeArea_mean_estimate_of_level_means` | Transfers level mean estimates to the cumulative area. |
| `T-heat` | `BrownianWinding.heatKernel` | Planar heat kernel, variance t per coordinate. |
| `T-kernel` | `BrownianWinding.bridgeU` | Exact bridge parameter u. |
| `T-kernel` | `BrownianWinding.bridgePhi` | Principal angle of the chord. |
| `T-kernel` | `BrownianWinding.besselKZero` | Classical integral with positive real argument. |
| `T-kernel` | `BrownianWinding.bridgeCoefficient` | Leading coefficient in (2.1). |
| `T-kernel` | `BrownianWinding.windingKernel` | Rational kernel in (2.2). |
| `T-kernel-bound` | `BrownianWinding.windingKernel_bounds` | Both inequalities in (2.8). |
| `T-bessel-bound` | `BrownianWinding.exp_mul_besselKZero_le` | Uniform envelope for the exponentially scaled Bessel function. |
| `T-bessel-bound` | `BrownianWinding.besselKZero_weighted_bound` | Weighted integral estimate (2.9); native proof checked. |
| `T-prop-3.1` | `BrownianWinding.bridgeCoefficient_eq_occupation_density` | Pointwise occupation identity (3.1). |
| `T-prop-3.1` | `BrownianWinding.integral_bridgeCoefficient` | Integrated identity (3.2); native proof checked. |
| `T-coefficient-weight` | `BrownianWinding.bridgeCoefficient_endpoint_log_bound` | The actual bridge coefficient has the endpoint logarithmic envelope (3.3). |
| `T-lem-3.3` | `BrownianWinding.bridgeCoefficient_small_set_bound` | Lemma 3.3(a); native proof checked. |
| `T-lem-3.3` | `BrownianWinding.bridgeCoefficient_log_weighted_bound` | Lemma 3.3(b); native proof checked. |
| `T-lifted-density` | `BrownianWinding.liftedEndpointLaw_eq_density` | Classical lifted endpoint law (2.3); see Brassesco 1992, Theorem 1 (2.4). |
| `T-prop-2.1` | `BrownianWinding.yorPhi_sub_eq_two_kernel_integral` | Algebra and integrability identify the resolvent difference with the article's rational kernel. |
| `T-winding` | `BrownianWinding.continuousOn_angularIncrement` | Joint continuity of the actual argument lift off the trace. |
| `T-winding` | `BrownianWinding.measurable_angularIncrement_joint` | Joint measurability of the actual argument lift. |
| `T-sectors` | `BrownianWinding.measurable_sectorArea` | Joint sector measurability gives measurable sector area. |
| `T-sectors` | `BrownianWinding.measurable_cumulativeArea` | Measurable area of the cumulative upper winding set. |
| `T-mean-reflection` | `BrownianWinding.bridgeCoefficient_chordReflection_ae` | The actual bridge coefficient is invariant under chord reflection. |
| `T-mean-reflection` | `BrownianWinding.integral_coefficient_mul_endpointAngle_zero` | The coefficient-weighted principal angle integrates to zero. |
| `T-mean-reflection` | `BrownianWinding.integral_coefficient_mul_incrementShift` | The coefficient-weighted increment shift integrates to h/(4π). |
| `T-mean-reflection` | `BrownianWinding.integral_wiener_disintegrate_terminal` | Actual Wiener endpoint integral disintegrates into the actual bridge law; endpoint independence is proved. |
| `T-prop-3.1` | `BrownianWinding.bridgeLaw_eval_marginal` | Actual planar Gaussian marginal of the Brownian bridge. |
| `T-heat` | `BrownianWinding.gaussianIncrement_density` | Planar Gaussian increment has the stated Lebesgue heat density. |
| `T-prop-3.1` | `BrownianWinding.bridgeLaw_eval_density` | Density of the actual bridge marginal in the interior of the interval. |
| `T-prop-3.1` | `BrownianWinding.bridgeLaw_eval_transitionDensity` | The actual bridge marginal equals the time-interior heat-kernel ratio. |
| `T-confinement` | `BrownianWinding.pi_normalizeRestrict_event_error` | Exact finite-product total variation estimate for separate conditioning. |
| `T-prop-2.1` | `BrownianWinding.bridgeWindingMass_eq_kernel` | The paper kernel law follows from the independently proved classical Yor atom formula. |
| `T-lem-2.2` | `BrownianWinding.bridgeWindingMass_uniform_expansion` | Uniform asymptotic expansion (2.5)–(2.7) for the actual bridge law from the registered Yor atom. |
| `T-mean-reflection` | `BrownianWinding.wiener_terminal_law` | Identifies the unit-time Wiener endpoint law. |
| `T-mean-reflection` | `BrownianWinding.ae_wiener_terminal_ne_zero` | The endpoint is almost surely nonzero. |
| `T-mean-reflection` | `BrownianWinding.integral_wiener_eq_terminal_bridge_integral` | Generic Fubini disintegration with endpoint–residual independence. The actual Wiener application supplies independence by theorem. |
| `T-mean-reflection` | `BrownianWinding.gaussianIncrement_covariance` | Exact covariance of linear tests for the isotropic planar Gaussian. |
| `T-mean-reflection` | `BrownianWinding.wiener_isGaussianProcess` | The canonical planar law yields a jointly Gaussian process. |
| `T-mean-reflection` | `BrownianWinding.wiener_terminal_residual_covariance_zero` | Cross covariance is zero for terminal and residual tests. |
| `T-mean-reflection` | `BrownianWinding.wiener_terminal_indep_pinnedResidual` | Endpoint and the whole centered bridge are independent. |
| `T-atom-tail` | `BrownianWinding.integerAtom` | Single-site atom of an integer law. |
| `T-atom-tail` | `BrownianWinding.AtomTailBounds` | Hypotheses of Lemma 4.1. |
| `T-jump-split` | `BrownianWinding.oneBigJump_dominant_unique` | The dominant-coordinate case is pairwise disjoint. |
| `T-jump-split` | `BrownianWinding.oneBigJump_exists_large_pair` | Two large coordinates for the complementary part. |
| `T-jump-split` | `BrownianWinding.exactSum_given_countable_rest` | Conditioning identity for exact-sum probabilities. |
| `T-jump-split` | `BrownianWinding.oneBigJump_split_probability` | Decomposes exact-sum probability into disjoint dominant and remaining contributions. |
| `T-jump-split` | `BrownianWinding.oneBigJump_remainder_le` | Bounds the exact-sum event on the complementary, multiple-large-coordinate part. |
| `T-lem-4.1` | `BrownianWinding.oneBigJump` | Full uniform distribution-level estimate (4.1), including both signs. |
| `T-cor-4.3` | `BrownianWinding.oneBigJumpAtLogScale` | Full logarithmic consequence (4.2), including the coefficient bound. |
| `T-jump-split` | `BrownianWinding.measureReal_abs_tail_le` | Uniform single-coordinate probability tail used to control the double-jump event. |
| `T-jump-split` | `BrownianWinding.truncated_abs_moment_le` | Explicit logarithmic bound for the truncated first moment. |
| `T-mesh` | `BrownianWinding.meshSize` | Even number of mesh steps. |
| `T-mesh` | `BrownianWinding.meshPolygon` | Continuous polygon interpolation. |
| `T-mesh` | `BrownianWinding.polygonTube` | Tube includes the return chord. |
| `T-mesh` | `BrownianWinding.GoodMesh` | Deterministic estimates in (5.2). |
| `T-lem-5.1` | `BrownianWinding.goodMeshProbability` | The exact original good-vertex event follows from the proved polygon winding, overlap, range, increments and tube-volume bounds. The public declaration retains its original statement. |
| `T-confinement` | `BrownianWinding.meshBridgeExit` | Short-bridge exit probability (6.1), via the registered Wiener coordinate supremum estimate. |
| `T-prop-6.1` | `BrownianWinding.confinedConditionalMean` | Exact uniform signed conditional mean (6.3), at fixed κ ≥ 2048. |
| `T-concentration` | `BrownianWinding.confinedConcentration` | Exact finite-mesh concentration (7.1). The pinned native replay uses the standard axioms. |
| `T-area-bound` | `BrownianWinding.sectorArea_le_radius` | Deterministic high-sector area bound (7.3) from an explicit half-plane logarithm. |
| `T-remark-1.2` | `BrownianWinding.mem_sector_iff_targetIndex` | Allows angular and Werner conventions to use the chord index. |
| `T-remark-1.2` | `BrownianWinding.wernerTargetIndex_near` | The target index in Werner's convention is within one of the sector level. |
| `T-area-bound` | `BrownianWinding.sectorArea_moment_bound` | The actual loop and motion satisfy the coarse sector-area moment (7.3). |
| `T-mass-loss` | `BrownianWinding.confinedCoefficientMassEstimates` | Exact integrated errors and discarded coefficient mass (6.5)–(6.7). |
| `T-index-sum` | `BrownianWinding.gluedIndex_eq_sum` | Verified winding-index decomposition (6.2) for the actual concatenation, polygon and active bridges. |
| `T-pointwise-confined` | `BrownianWinding.pointwiseConfinedSector` | Exact equation (6.4), using the proved Yor bridge atom. |
| `T-mesh-potential` | `BrownianWinding.walkPotential_exponential_tail` | Exact (5.3), with pinned native checks of product-walk concatenation, factorial moments, and the exponential tail. |
| `T-mesh-potential` | `BrownianWinding.gaussianWalk_potential_bounds` | Uniform disk and capped inverse-square potential bounds via the Gaussian marginals, layer cake and the harmonic bound. Exact pinned native proof. |
| `T-mesh-overlap` | `BrownianWinding.meshOverlapProbability` | Exact translated-lattice disk-overlap event and polynomial failure bound for both laws. |
| `T-mesh-overlap` | `BrownianWinding.meshOverlapProbability_uniform` | Stronger estimate for every fixed κ ≥ 128(β+10), with one constant uniform in n and both laws. |
| `T-mesh-winding` | `BrownianWinding.gaussianAngle_secondMoment` | Gaussian one-step polygon angular second-moment inequality (5.4), via a deterministic argument bound. |
| `T-mesh-winding` | `BrownianWinding.wiener_angularIncrement_condExp_bounds` | Original sampled Wiener angles have conditional mean zero and predictable second moments bounded by the inverse-square cap. |
| `T-mesh-winding` | `BrownianWinding.sampledWienerAngle_freedman` | Freedman's exponential tail for the finite sum of actual sampled Wiener angles. |
| `T-mesh-winding` | `BrownianWinding.sampledWiener_inverseSquare_cap_tail` | Uniform Kac bound on the sampled inverse-square angular variance cap for motion. |
| `T-mesh-winding` | `BrownianWinding.sampledWiener_angleTail_polynomial` | Uniform pointwise angular tail at the mesh log-squared threshold. |
| `T-mesh-winding` | `BrownianWinding.meshPolygonPrincipalAngleSum_eq_half_diff` | The full polygon angle sum is the difference of the two forward-oriented half-path sums. |
| `T-mesh-winding` | `BrownianWinding.meshPolygonPrincipalAngleSum_loop_tail` | Transfers the pointwise motion angular bounds to both normalized halves of the loop. |
| `T-mesh-winding` | `BrownianWinding.meshPolygon_abs_index_le_of_grid_angle_bounds_off_trace` | Transfers the off-trace lattice angle bound to the winding index at every point off the closed tube. |
| `T-mesh-winding` | `BrownianWinding.meshWindingProbability` | Exact motion and loop polygon-winding bound verified by pinned native Lean with only standard axioms. See G1C_mesh_winding_axioms.txt. |
| `T-mesh-disintegration` | `BrownianWinding.meshBridgeDisintegration` | Exact product bridge conditional law given vertices. Its implementation is verified by the pinned native replay, with standard axioms. |
| `T-confinement` | `BrownianWinding.confinedProduct_event_error` | Product total variation bound from coordinate exits, proved for the actual confinement laws. |
| `T-thm-1.1` | `BrownianWinding.integral_le_threshold_add_tail` | Cauchy–Schwarz step for truncating the p-th moment on the large-error event. |
| `T-thm-1.1` | `BrownianWinding.integral_abs_rpow_le_windingRate_of_tail` | Deduces the p-th moment rate from the required polynomial tail and coarse 2p moment. |
| `T-tail` | `BrownianWinding.singleLevelTail` | The exact signed original-law tail (7.2) follows from the §6 conditional mean. |
| `T-thm-1.1` | `BrownianWinding.singleLevelAsymptotics` | The original-law tail and coarse moment estimates give the almost-sure and Lp rates with fixed-duration scaling. |
| `T-cor-1.3` | `BrownianWinding.loopSectorMoments` | The exact signed loop mean centers the second moment. The proof includes convergence for all p>0 and the nonnegative second-moment remainder. |
| `T-prop-1.4` | `BrownianWinding.motionSectorMeans` | Proposition 1.4, including uniform signed mean errors and the L^p lower bound. |
| `T-cor-1.5` | `BrownianWinding.cumulativeAsymptotics` | The one-sided sum of chord areas has the Lp and almost-sure rates and the second-order mean for both laws. |
| `T-weighted-conditional-mean` | `BrownianWinding.meshExpectedOccupation_close_to_meshOccupationSum` | Exact bridge expectation versus left mesh sum. |
| `T-weighted-conditional-mean` | `BrownianWinding.confinedWeightedMean_close_to_expectedOccupation` | Signed weighted conditional mean with the original normalization. |
| `T-weighted-conditional-mean` | `BrownianWinding.confinedWeightedMean_sectorRate` | Uniform rate at each fixed admissible range parameter. |
| `T-weighted-occupation-mesh` | `BrownianWinding.meshOccupation_glueMesh_close_of_confined` | Deterministic Lipschitz estimate on every confined glued mesh path. |
| `T-weighted-tail` | `BrownianWinding.weightedSectorTail` | Exact weighted original-law tail with a single sum of short-bridge exit probabilities. |
| `T-thm-1.6` | `BrownianWinding.singleSectorOccupation` | Sector measures converge on a common event, with quantitative assertions for each fixed test and duration. |
| `T-prop-3.1` | `BrownianWinding.bridge_expected_occupation_heatKernel` | Expected occupation of the actual bridge by Tonelli in the unit time parameter. |
| `T-prop-3.1` | `BrownianWinding.bridge_expected_occupation_physical_heatKernel` | Actual bridge occupation in original physical time. |
| `T-prop-3.1` | `BrownianWinding.bridge_expected_occupation_coefficient` | The expected physical-time bridge occupation equals the measure with density 2πc. |
| `T-thm-1.1` | `BrownianWinding.hasSectorRate_of_tail_and_moment` | Polynomial error tails and coarse moments imply the Lp and almost-sure rates. |
| `T-confinement` | `BrownianWinding.bridgePath_dist_le` | The path radius of a rescaled Wiener bridge is controlled by its endpoint increment and Wiener sup norm. |
| `T-confinement` | `BrownianWinding.bridgeExit_le_wienerSup` | The confined short-bridge exit probability is bounded by the actual Wiener sup-norm tail at R/4. |
| `T-index-sum` | `BrownianWinding.cellTime_meshCellParameter` | The clipped mesh time recovers its local parameter on the corresponding closed cell. |
| `T-index-sum` | `BrownianWinding.meshPolygon_meshCellParameter` | The polygon is the affine endpoint interpolation on each closed cell. |
| `T-index-sum` | `BrownianWinding.glueMesh_meshCellParameter` | Evaluation of the actual glued path on each closed cell equals its corresponding short bridge. |
| `T-index-sum` | `BrownianWinding.not_mem_pathTrace_of_not_mem_glueMesh` | A point off the glued path trace is off every constituent short-bridge trace. |
| `T-confinement` | `BrownianWinding.wiener_sup_tail` | Planar sup-norm Gaussian tail via the union of two coordinate supremum events. |
| `T-index-sum` | `BrownianWinding.angularIncrement_affineChordPath` | A straight chord avoiding the observation point has principal angular increment equal to its endpoint ratio angle. |
| `T-index-sum` | `BrownianWinding.angularIncrement_eq_of_log_lift` | A continuous exponential logarithm computes the canonical angular increment. |
| `T-index-sum` | `BrownianWinding.gluedAngularIncrement_eq_sum` | The angular increment of the concatenated path telescopes over its constituent closed cells. |
| `T-index-sum` | `BrownianWinding.chordClosedIndex_eq_zero_of_staysIn_ball` | A path contained in a ball has zero chord-closed index outside that ball. |
| `T-index-sum` | `BrownianWinding.sum_bridgeIndices_eq_active_sum` | Only active confinement disks can contribute to the bridge index sum. |
| `T-mass-loss` | `BrownianWinding.bridgeCoefficient_lintegral_outside_confinement_le` | Nonnegative occupation density outside the confinement set is bounded by duration times exit probability. |
| `T-mass-loss` | `BrownianWinding.bridgeCoefficient_integral_outside_confinement_le` | The paper's real-normalized single-bridge mass loss outside a measurable confinement set. |
| `T-mass-loss` | `BrownianWinding.bridgeCoefficient_integral_outside_ball_le` | Mass loss outside the confinement disk is bounded by the short-bridge exit probability times h/(2π). |
| `T-mass-loss` | `BrownianWinding.sum_bridgeCoefficient_integral_outside_confinement_le` | Total coefficient loss across a finite family under a uniform exit probability bound. |
| `T-mass-loss` | `BrownianWinding.meshCoefficient_massOutside_le` | Equation (6.6) for the original unit mesh, with total outside-disk mass at most η/(2π). |
| `T-lem-2.2` | `BrownianWinding.bridgeKernelMass_uniform_expansion` | Both uniform signed atom-error bounds, the leading upper bound and the Bessel coefficient bound for the kernel. |
| `T-index-sum` | `BrownianWinding.meshTargetIndex_displacement` | The target index minus the good polygon winding stays within the polygon bound plus one of the requested signed level. |
| `T-area-bound` | `BrownianWinding.integrable_rpow_of_gaussian_tail` | Every positive real moment of a nonnegative random variable with a Gaussian upper tail is finite. |
| `T-area-bound` | `BrownianWinding.memLp_of_norm_gaussian_tail` | A Gaussian upper norm tail gives norm finiteness for each finite positive exponent. |
| `T-area-bound` | `BrownianWinding.wiener_path_memLp` | Actual motion paths have every finite positive norm moment. |
| `T-area-bound` | `BrownianWinding.wiener_sup_memLp` | The actual Wiener uniform norm has every finite positive moment. |
| `T-area-bound` | `BrownianWinding.unitBridge_path_memLp` | Actual unit loop paths have every finite positive norm moment. |
| `T-area-bound` | `BrownianWinding.unitBridge_sup_memLp` | The actual unit loop uniform norm has every finite positive moment. |
| `T-pointwise-confined` | `BrownianWinding.activeCoefficient_eq_sum_activeBridgeIndices` | The actual geometric coefficient is the sum over the active mesh indices. |
| `T-pointwise-confined` | `BrownianWinding.activeCoefficient_eq_sum_activeBridgeEnumeration` | The active coefficients reindex exactly over Fin of the overlap count. |
| `T-pointwise-confined` | `BrownianWinding.activeCoefficient_nonneg` | The leading active coefficient is nonnegative everywhere. |
| `T-pointwise-confined` | `BrownianWinding.activeCoefficient_le_sum_bridgeCoefficient` | The active coefficient is bounded by the full mesh coefficient sum. |
| `T-pointwise-confined` | `BrownianWinding.chordClosedIndex_nonzero_atom_eq_off_trace` | The nonzero chord index event is already off the path trace. |
| `T-pointwise-confined` | `BrownianWinding.not_mem_meshSegment_of_not_mem_polygonTube` | A point outside the polygon tube lies off all constituent mesh segments. |
| `T-pointwise-confined` | `BrownianWinding.logPlus_inv_bridgeU_le_off_polygonTube` | Outside the tube the logarithmic atom weight is bounded by 80 log n. |
| `T-pointwise-confined` | `BrownianWinding.meshBridge_integerAtom_eq_bridgeWindingMass` | The nonzero integer atom under the actual short unconfined bridge law is the bridge winding mass. |
| `T-pointwise-confined` | `BrownianWinding.meshBridge_atomTailBounds` | Arbitrary selections of real mesh bridges satisfy the local large-jump atom hypotheses at scale 81 log n. |
| `T-area-bound` | `BrownianWinding.sectorArea_moment_bound_of_wiener_radius` | The deterministic sector area bound transfers uniform path moments to the coarse normalized area-error moment. |
| `T-tail` | `BrownianWinding.meshExponentialTail_le_rpow` | The exponential tail error in (7.2) is bounded by every prescribed inverse power uniformly for x≥3. |
| `T-tail` | `BrownianWinding.singleLevelPolynomialTail` | Absorbs the exponential term in (7.2). |
| `T-coefficient-weight` | `BrownianWinding.integral_disk_log` | The exact planar mass of the radius-a truncated logarithm equals πa²/2. |
| `T-coefficient-weight` | `BrownianWinding.integral_logPlus_ratio_on_set_sharp` | The exact small-set logarithmic estimate with factor α/2, including α=0. |
| `T-thm-1.1` | `BrownianWinding.sectorArea_motionPath` | At fixed positive duration, the scaled path has the same winding sectors up to spatial dilation and time-scaled area. |
| `T-thm-1.1` | `BrownianWinding.areaError_motionPath` | The normalized winding area error scales by the fixed positive duration. |
| `T-prop-3.1` | `BrownianWinding.integrable_bridgeCoefficient` | Planar integrability of the bridge occupation coefficient follows from its exact mass. |
| `T-lem-3.3` | `BrownianWinding.ae_off_bridge_segment` | A prescribed bridge's straight segment has zero planar Lebesgue measure. |
| `T-lem-3.3` | `BrownianWinding.bridgeCoefficient_log_weighted_integrable_bound` | The exact weight in Lemma 3.3(b) times the bridge coefficient is integrable, with mass at most a constant times the duration. |
| `T-borel-cantelli` | `MeasureTheory.ae_finite_setOfPred_mem` | Countable-family first Borel–Cantelli lemma already used in MainResult.lean. |
| `T-sectors` | `BrownianWinding.sectorArea` | Existing planar Lebesgue area definition, used throughout the audited project. |
| `T-prop-1.4` | `BrownianWinding.motionSectorMeans_core` | Uses terminal bridge disintegration, the uniform atom expansion and a logarithmically weighted integral. |
| `T-mesh-potential` | `BrownianWinding.finset_sum_pow_succ_le_suffix` | Finite nonnegative ordered-suffix power inequality for the Gaussian-walk Kac proof. |
| `EXT-yor-bridge-atom` | `BrownianWinding.External.yorBridgeAtom` | Terminal bridge disintegration, polar branches, continuities, and the exact lifted density identify the atom at every endpoint off the chord. |
| `EXT-wiener-coordinate-maximal` | `BrownianWinding.External.wiener_coordinate_sup_tail` | The existing interface now invokes the exact pinned native proof with only standard axioms. See G2_wiener_coordinate_supremum_native.txt and the original winding replay. |
| `T-confined-oscillation` | `BrownianWinding.mem_sector_glueMesh_iff_off_cell_disk` | Single-bridge replacement preserves membership off the disk. |
| `T-confined-oscillation` | `BrownianWinding.sectorArea_glueMesh_bounded_difference` | Unweighted area oscillation is bounded by the disk area. |
| `T-confined-oscillation` | `BrownianWinding.sectorIntegral_glueMesh_bounded_difference` | Oscillation of a bounded measurable real test on the sector. |
| `T-confined-oscillation` | `BrownianWinding.sectorMeasureIntegral_glueMesh_bounded_difference` | Normalized oscillation of the sector measure test. |
| `EXT-bounded-differences` | `BrownianWinding.subgaussian_centered_of_oscillation` | One-variable Hoeffding bound. |
| `EXT-bounded-differences` | `BrownianWinding.subgaussian_centered_prod` | Centering and Fubini on an independent pair. |
| `EXT-bounded-differences` | `BrownianWinding.subgaussian_fin_boundedDifferences` | Finite product McDiarmid MGF estimate. |
| `EXT-bounded-differences` | `BrownianWinding.finite_boundedDifferences` | Two-sided finite product McDiarmid tail. |
| `T-mesh-tube-volume` | `BrownianWinding.polygonLength_le_of_vertex_bounds` | Exact bound R√T/2+R for the polygonal length, including the return segment. |
| `T-mesh-tube-volume` | `BrownianWinding.polygonTube_bounds_of_vertex_bounds` | Exact deterministic closed tube area bound and its asymptotic estimate in the mesh scale. |
| `T-weighted-concentration` | `BrownianWinding.confinedWeightedConcentration` | Exact weighted, normalized confined-sector bound with its conditional center and squared test bound. |
| `T-mesh-range-increments` | `BrownianWinding.meshRangeIncrementsProbability` | The exact uniform motion and loop bound uses the proved Wiener coordinate supremum wrapper. The full winding capsule verifies this actual range bound with only standard axioms. The coefficient is 12 for κ≥128(β+10). |
| `T-mesh-range-increments` | `BrownianWinding.measurableSet_meshRangeIncrementEvent` | The two events are measurable in the mesh vertices. |
| `T-loop-half-comparison` | `BrownianWinding.halfLoopLikelihood_eq_heatKernel_ratio` | Exact identity 2 exp(−\|x\|²) for the Gaussian endpoint likelihood. |
| `T-loop-half-comparison` | `BrownianWinding.unitLoop_bothHalves_eq_withDensity` | Path-valued measure identity for both halves. |
| `T-loop-half-comparison` | `BrownianWinding.unitLoop_bothHalves_le_twice_wiener` | Both half paths are dominated by twice the Wiener half-path law. |
| `EXT-freedman` | `BrownianWinding.measure_abs_sum_le_freedman` | Restricted two-sided martingale tail with predictable variation and the precise constant required in §5. |
| `T-remark-1.2` | `BrownianWinding.wernerSector_target` | Closed-index equality, distance one and endpoint invariance for the original Werner sector. |
| `T-remark-1.2` | `BrownianWinding.wernerConventionAsymptotics` | Original area and occupation conclusions specialized to Werner, including every positive motion duration. |
| `T-lifted-density` | `BrownianWinding.besselLaplace_normalization` | Identity of the Bessel normalization with the scalar backward Laplace test. |
| `T-lifted-density` | `BrownianWinding.integral_bessel_laplace_series` | Exact Laplace integral of the nonnegative Gamma series. |
| `T-lifted-density` | `BrownianWinding.integrableOn_besselIFirst_order` | Absolute integrability in the Bessel order in the Fourier integral. |
| `T-lifted-density` | `BrownianWinding.harmonicRadial_derivatives` | Radial-product derivative and the cancellation with the angular Laplacian. |
| `T-lifted-density` | `BrownianWinding.measurable_liftedEndpointDensity_weight` | Borel measurability with the original positive-radius factor. |
| `EXT-loop-mean` | `BrownianWinding.loopChordSectorArea_mean` | Exact cyclic winding area mean for every nonzero signed level, obtained by integrating the proved Yor atom. |
| `T-path` | `BrownianWinding.planarWienerMeasure` | Added for the stage-two native proof audit. |
| `T-path` | `BrownianWinding.isPlanarWienerLaw_planarWienerMeasure` | Added for the stage-two native proof audit. |
| `T-path` | `BrownianWinding.measurable_bridgePath` | Added for the stage-two native proof audit. |
| `T-lifted-density` | `BrownianWinding.besselIFirst` | Added for the stage-two native proof audit. |
| `T-lifted-density` | `BrownianWinding.liftedEndpointDensity` | Added for the stage-two native proof audit. |
| `EXT-yor-bridge-atom` | `BrownianWinding.External.yorPhi` | Added for the stage-two native proof audit. |
| `EXT-bessel-dlmf` | `BrownianWinding.besselRepresentations` | Added for the stage-two native proof audit. |
| `EXT-bessel-dlmf` | `BrownianWinding.besselIFirst_eq_schlafliI` | Added for the stage-two native proof audit. |
| `EXT-bessel-dlmf` | `BrownianWinding.ae_besselIFirst_eq_schlafli_abelform` | Added for the stage-two native proof audit. |
| `EXT-kac-moments` | `BrownianWinding.gaussianWalk_kac_moment_bound` | Added for the stage-two native proof audit. |
| `EXT-cover-heat-kernel` | `BrownianWinding.liftedEndpointLaw_eq_density_from_grid` | Added for the stage-two native proof audit. |
| `T-lifted-density` | `BrownianWinding.integral_liftedBackwardTest_terminal` | Added for the stage-two native proof audit. |
| `T-lifted-density` | `BrownianWinding.liftedEndpoint_power_laplace_fourier_transform_explicit` | Added for the stage-two native proof audit. |
| `EXT-yor-bridge-atom` | `BrownianWinding.lintegral_motion_terminal_joint` | Added for the stage-two native proof audit. |
| `EXT-yor-bridge-atom` | `BrownianWinding.motion_terminal_gaussian_density` | Added for the stage-two native proof audit. |
| `T-thm-1.1` | `BrownianWinding.wienerSingleLevelAsymptotics` | Added for the stage-two native proof audit. |
| `T-remark-1.2` | `BrownianWinding.wienerWernerConventionAsymptotics` | Added for the stage-two native proof audit. |
| `T-cor-1.3` | `BrownianWinding.wienerLoopSectorMoments` | Added for the stage-two native proof audit. |
| `T-prop-1.4` | `BrownianWinding.wienerMotionSectorMeans` | Added for the stage-two native proof audit. |
| `T-cor-1.5` | `BrownianWinding.wienerCumulativeAsymptotics` | Added for the stage-two native proof audit. |
| `T-thm-1.6` | `BrownianWinding.wienerSingleSectorOccupation` | Added for the stage-two native proof audit. |

## 分项检查记录

- 第 4 节的[局部概率估计](reports/audits/G1B_local_jump_axioms.txt)和第 5 节的[多边形绕数界](reports/audits/G1C_mesh_winding_axioms.txt)
- 第 6 节的[离开圆盘概率](reports/audits/G1C_tail_and_exit_axioms.txt)及[限制后的乘积测度](reports/audits/G1C_confinement_exact.txt)
- 第 7 节的[扇区面积矩](reports/audits/G1C_sector_moment_axioms.txt)和[Wiener 坐标最大值界](reports/audits/G2_wiener_coordinate_supremum_native.txt)

这些文件保留了开发过程中各项检查当时的结果。最终依赖请按声明名查阅[阶段二审计](audit/validation.json)。

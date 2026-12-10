import BrownianWinding.BridgeEstimates
import BrownianWinding.ChordReflection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

namespace BrownianWinding

open MeasureTheory Set

/-- The phase used in the bridge coefficient changes sign under reflection
in the chord line, off that line. -/
theorem bridgePhi_chordReflection {z y : ℂ} (hz : z ≠ 0)
    (hy : y ∉ Submodule.span ℝ {z}) :
    bridgePhi 0 z (chordReflection z hz y) = -bridgePhi 0 z y := by
  have h := normalizedEndpointAngle_reflect hz hy
  simp only [normalizedEndpointAngle, ← neg_div] at h
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  simpa only [bridgePhi, zero_sub] using mul_right_cancel₀ hpi ((div_eq_div_iff hpi hpi).mp h)

/-- The coefficient is invariant under chord reflection almost everywhere. -/
theorem bridgeCoefficient_chordReflection_ae (h : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∀ᵐ y : ℂ ∂volume, bridgeCoefficient h 0 z (chordReflection z hz y) =
      bridgeCoefficient h 0 z y := by
  have hline : ∀ᵐ y : ℂ ∂volume, y ∉ Submodule.span ℝ {z} := by
    rw [ae_iff]
    simpa using volume_chordLine_zero hz
  filter_upwards [hline] with y hy
  have hU : bridgeU h 0 z (chordReflection z hz y) = bridgeU h 0 z y := by
    simp only [bridgeU, zero_sub, norm_neg, chordReflection_distance_origin,
      chordReflection_distance_endpoint]
  simp only [bridgeCoefficient, hU, bridgePhi_chordReflection hz hy, Real.cos_neg]

/-- The signed principal angle has zero integral against the actual bridge
coefficient. -/
theorem integral_coefficient_mul_endpointAngle_zero (h : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (∫ y : ℂ, bridgeCoefficient h 0 z y * normalizedEndpointAngle z y) = 0 :=
  integral_weight_mul_endpointAngle_zero hz (bridgeCoefficient h 0 z)
    (bridgeCoefficient_chordReflection_ae h hz)

/-- The angular-sector shift has weighted integral h/(4π). -/
theorem integral_coefficient_mul_incrementShift {h : ℝ} (hh : 0 < h)
    {z : ℂ} (hz : z ≠ 0) :
    (∫ y : ℂ, bridgeCoefficient h 0 z y *
      normalizedIncrementShift (normalizedEndpointAngle z y)) = h / (4 * Real.pi) := by
  have hmass := integral_bridgeCoefficient hh 0 z
  have hInt : Integrable (bridgeCoefficient h 0 z) := by
    by_contra hc
    rw [integral_undef hc] at hmass
    exact (ne_of_gt (by positivity : 0 < h / (2 * Real.pi))) hmass.symm
  have hφ : Measurable (normalizedEndpointAngle z) := by
    unfold normalizedEndpointAngle
    exact (Complex.measurable_arg.comp
      ((measurable_const.sub measurable_id).div measurable_id.neg)).div measurable_const
  have hshift : Measurable (fun y : ℂ =>
      normalizedIncrementShift (normalizedEndpointAngle z y)) := by
    unfold normalizedIncrementShift
    exact Measurable.ite (measurableSet_le measurable_const hφ) hφ (measurable_const.add hφ)
  have hWeighted : Integrable (fun y => bridgeCoefficient h 0 z y *
      normalizedIncrementShift (normalizedEndpointAngle z y)) := by
    apply hInt.mono'
    · exact hInt.aestronglyMeasurable.mul hshift.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => by
        have hφBounds := normalizedEndpointAngle_mem z y
        have hshiftBounds := normalizedIncrementShift_mem hφBounds
        have hc := bridgeCoefficient_nonneg h 0 z y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, abs_of_nonneg hshiftBounds.1]
        simpa using mul_le_mul_of_nonneg_left hshiftBounds.2.le hc
  rw [integral_weight_mul_incrementShift hz (bridgeCoefficient h 0 z)
    (bridgeCoefficient_chordReflection_ae h hz) hWeighted, hmass]
  ring

end BrownianWinding

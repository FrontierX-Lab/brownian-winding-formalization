import BrownianWinding.BridgeOccupation
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

namespace BrownianWinding

open scoped BoundedContinuousFunction

open MeasureTheory Set
open scoped ENNReal

theorem normalizedTimeMeasure_mass : normalizedTimeMeasure univ = 1 := by
  unfold normalizedTimeMeasure
  rw [comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

theorem occupationMeasure_mass (h : ℝ) (w : PlanarPath) :
    occupationMeasure h w univ = ENNReal.ofReal h := by
  unfold occupationMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply w.continuous.measurable MeasurableSet.univ,
    preimage_univ]
  change ENNReal.ofReal h * normalizedTimeMeasure univ = _
  rw [normalizedTimeMeasure_mass, mul_one]

theorem occupation_integral_time (h : ℝ) (w : PlanarPath) (f : ℂ →ᵇ ℝ) :
    (∫ x, f x ∂occupationMeasure h w) = (ENNReal.ofReal h).toReal * ∫ t, f (w t) ∂normalizedTimeMeasure := by
  rw [occupationMeasure, integral_smul_measure, smul_eq_mul, integral_map w.continuous.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  rfl

theorem measurable_occupation_integral (h : ℝ) (f : ℂ →ᵇ ℝ) :
    Measurable (fun w : PlanarPath => ∫ x, f x ∂occupationMeasure h w) := by
  letI : IsProbabilityMeasure normalizedTimeMeasure := ⟨normalizedTimeMeasure_mass⟩
  have he : Continuous (fun p : PlanarPath × unitInterval => p.1 p.2) := continuous_eval
  have hM := (f.continuous.comp he).measurable.stronglyMeasurable.integral_prod_right'
    (ν := normalizedTimeMeasure)
  simp_rw [occupation_integral_time]
  exact measurable_const.mul hM.measurable

theorem occupation_integral_abs_le (h : ℝ) (w : PlanarPath) (f : ℂ →ᵇ ℝ) :
    |(∫ y, f y ∂occupationMeasure h w)| ≤ (ENNReal.ofReal h).toReal * ‖f‖ := by
  let P := occupationMeasure h w
  haveI : IsFiniteMeasure P := ⟨by change occupationMeasure h w univ < ∞; simp [occupationMeasure_mass]⟩
  have hb := norm_integral_le_of_norm_le_const (μ := P) (f := (f : ℂ → ℝ))
    (ae_of_all _ fun y => f.norm_coe_le_norm y)
  simpa only [P, Real.norm_eq_abs, measureReal_def, occupationMeasure_mass, mul_comm] using hb

end BrownianWinding

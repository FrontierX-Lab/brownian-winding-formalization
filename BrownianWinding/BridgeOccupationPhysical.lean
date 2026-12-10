import BrownianWinding.BridgeOccupation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- Expected occupation of the actual pinned bridge, integrated in its physical time. -/
theorem bridge_expected_occupation_physical_heatKernel {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h : ℝ} (hh : 0 < h) (x z : ℂ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, ∫⁻ y, f y ∂occupationMeasure h w ∂bridgeLaw μ h x z) =
      ∫⁻ s in Ioo 0 h, ∫⁻ y : ℂ, ENNReal.ofReal
        (heatKernel s x y * heatKernel (h - s) y z / heatKernel h x z) * f y ∂volume := by
  let g (s : ℝ) : ℝ≥0∞ := ∫⁻ y : ℂ, ENNReal.ofReal
    (heatKernel s x y * heatKernel (h - s) y z / heatKernel h x z) * f y ∂volume
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ h hh.ne'
  have hpre : e ⁻¹' Icc 0 h = Icc 0 1 := by
    change (fun t : ℝ => h * t) ⁻¹' Icc 0 h = Icc 0 1
    rw [preimage_const_mul_Icc₀ _ _ hh, zero_div, div_self hh.ne']
  have hMeasure : ((volume : Measure ℝ).restrict (Icc 0 1)).map e =
      ENNReal.ofReal h⁻¹ • (volume : Measure ℝ).restrict (Icc 0 h) := by
    rw [← hpre, ← Measure.restrict_map e.measurable measurableSet_Icc]
    change ((Measure.map (h * ·) (volume : Measure ℝ)).restrict (Icc 0 h)) = _
    rw [Real.map_volume_mul_left hh.ne', abs_of_pos (inv_pos.mpr hh), Measure.restrict_smul]
  have hOne : ENNReal.ofReal h * ENNReal.ofReal h⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hh.le, mul_inv_cancel₀ hh.ne', ENNReal.ofReal_one]
  rw [bridge_expected_occupation_heatKernel hμ hh x z hf]
  change ENNReal.ofReal h *
    (∫⁻ t : unitInterval, g (e t) ∂normalizedTimeMeasure) = ∫⁻ s in Ioo 0 h, g s
  unfold normalizedTimeMeasure
  rw [lintegral_subtype_comap measurableSet_Icc (fun u : ℝ => g (e u)),
    ← lintegral_map_equiv g e, hMeasure, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, hOne, one_mul, restrict_Ioo_eq_restrict_Icc]

#print axioms bridge_expected_occupation_physical_heatKernel

end BrownianWinding

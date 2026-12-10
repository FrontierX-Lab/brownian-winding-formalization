import BrownianWinding.BridgeMarginal
import BrownianWinding.GaussianHeatDensity

namespace BrownianWinding

open MeasureTheory
open scoped ENNReal NNReal

/-- The endpoint factor of terminal disintegration uses the Gaussian heat
density with starting point x and physical time h. -/
theorem motion_terminal_gaussian_density {h : ℝ} (hh : 0 < h) (x : ℂ) :
    (Measure.map (fun z : ℂ => x + Real.sqrt h • z) (gaussianIncrement 1)) =
      (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (planarGaussianDensity h x z)) := by
  let variance := h.toNNReal
  have hVariance : variance ≠ 0 := (Real.toNNReal_pos.mpr hh).ne'
  have hcoe : (variance : ℝ) = h := Real.coe_toNNReal h hh.le
  let S : ℂ → ℂ := fun z => Real.sqrt h • z
  let T : ℂ → ℂ := fun z => x + z
  have hS : Measurable S := by
    change Measurable (fun z : ℂ => Real.sqrt h • z)
    exact (measurable_id : Measurable (fun z : ℂ => z)).const_smul (Real.sqrt h)
  have hT : Measurable T := measurable_const.add measurable_id
  have hScale : Measure.map S (gaussianIncrement 1) = gaussianIncrement variance := by
    change Measure.map (fun z : ℂ => Real.sqrt h • z) (gaussianIncrement 1) = _
    rw [gaussianIncrement_map_real_smul]
    simp only [Real.sq_sqrt hh.le, NNReal.coe_one, mul_one, variance]
  change (gaussianIncrement 1).map (T ∘ S) = _
  rw [← Measure.map_map hT hS, hScale]
  simpa only [hcoe] using translated_gaussianIncrement_density variance hVariance x

#print axioms motion_terminal_gaussian_density

end BrownianWinding

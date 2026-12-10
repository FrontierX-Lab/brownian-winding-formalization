import BrownianWinding.BridgeMarginal
import BrownianWinding.GaussianHeatDensity

namespace BrownianWinding

open MeasureTheory
open scoped ENNReal NNReal

/-- The one-time law of the actual pinned bridge has its planar Gaussian density. -/
theorem bridgeLaw_eval_density {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) (x z : ℂ) (t : unitInterval) (ht₀ : 0 < (t : ℝ))
    (ht₁ : (t : ℝ) < 1) :
    Measure.map (fun w : PlanarPath => w t) (bridgeLaw μ h x z) =
      (volume : Measure ℂ).withDensity (fun y => ENNReal.ofReal
        (planarGaussianDensity (h * (t : ℝ) * (1 - (t : ℝ)))
          ((1 - (t : ℝ)) • x + (t : ℝ) • z) y)) := by
  have hVar : 0 < h * (t : ℝ) * (1 - (t : ℝ)) := mul_pos (mul_pos hh ht₀) (sub_pos.mpr ht₁)
  have hVarNN : (h * (t : ℝ) * (1 - (t : ℝ))).toNNReal ≠ 0 := by
    intro he
    have hh' := Real.coe_toNNReal _ hVar.le
    rw [he, NNReal.coe_zero] at hh'
    exact hVar.ne' hh'.symm
  rw [bridgeLaw_eval_marginal hμ hh.le x z t, translated_gaussianIncrement_density _ hVarNN,
    Real.coe_toNNReal _ hVar.le]

#print axioms bridgeLaw_eval_density

end BrownianWinding

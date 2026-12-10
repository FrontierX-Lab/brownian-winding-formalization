import BrownianWinding.BridgeMarginalDensity
import BrownianWinding.BridgeGaussian

namespace BrownianWinding

open MeasureTheory
open scoped ENNReal

/-- The one-time law of the original bridge in terms of the original transition kernels. -/
theorem bridgeLaw_eval_transitionDensity {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) (x z : ℂ) (t : unitInterval) (ht₀ : 0 < (t : ℝ))
    (ht₁ : (t : ℝ) < 1) :
    Measure.map (fun w : PlanarPath => w t) (bridgeLaw μ h x z) =
      (volume : Measure ℂ).withDensity (fun y =>
        ENNReal.ofReal (heatKernel (h * (t : ℝ)) x y *
          heatKernel (h - h * (t : ℝ)) y z / heatKernel h x z)) := by
  rw [bridgeLaw_eval_density hμ hh x z t ht₀ ht₁]
  congr 1
  funext y
  have hs := mul_pos hh ht₀
  have hsh : h * (t : ℝ) < h := by simpa only [mul_one] using mul_lt_mul_of_pos_left ht₁ hh
  have hRatio := heatKernel_bridge_factorization hs hsh x z y
  have hTime : (h * (t : ℝ)) / h = (t : ℝ) := by field_simp
  have hRest : (h - h * (t : ℝ)) / h = 1 - (t : ℝ) := by
    field_simp
  have hVar : h * (t : ℝ) * (h - h * (t : ℝ)) / h = h * (t : ℝ) * (1 - (t : ℝ)) := by
    field_simp
  rw [hVar, hRest, hTime] at hRatio
  apply congrArg ENNReal.ofReal
  change planarGaussianDensity _ _ _ = _
  rw [hRatio]
  simp only [planarGaussianDensity, heatKernel, div_eq_mul_inv]
  ring

#print axioms bridgeLaw_eval_transitionDensity

end BrownianWinding

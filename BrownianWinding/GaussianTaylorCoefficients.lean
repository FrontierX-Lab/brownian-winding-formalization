import BrownianWinding.BridgeMarginal

namespace BrownianWinding

open ProbabilityTheory MeasureTheory
open scoped NNReal ProbabilityTheory

/-- A centered Gaussian step averages a quadratic product to its covariance.
The mean premise is the existing gaussianIncrement_integral_dual theorem. -/
theorem integral_gaussianStep_dual_mul (v : ℝ≥0) (L M : StrongDual ℝ ℂ)
    (hCenter : (∫ z, L z ∂gaussianIncrement v) = 0) :
    (∫ z, L z * M z ∂gaussianIncrement v) =
      (v : ℝ) * (L 1 * M 1 + L Complex.I * M Complex.I) := by
  have hG := gaussianIncrement_isGaussian v
  have hL := IsGaussian.memLp_dual (gaussianIncrement v) L 2 (by simp)
  have hM := IsGaussian.memLp_dual (gaussianIncrement v) M 2 (by simp)
  have h := gaussianIncrement_covariance v L M
  rw [covariance_eq_sub hL hM, hCenter, zero_mul, sub_zero] at h
  exact h

#print axioms integral_gaussianStep_dual_mul

end BrownianWinding

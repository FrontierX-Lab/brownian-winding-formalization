import BrownianWinding.BridgeMarginal
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Positivity

namespace BrownianWinding

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem integrable_gaussianStep_norm_pow (v : ℝ≥0) (p : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ p) (gaussianIncrement v) := by
  have hG := gaussianIncrement_isGaussian v
  exact (IsGaussian.memLp_id (gaussianIncrement v) p (by simp)).integrable_norm_pow'

/-- The planar Gaussian norm moments scale with the corresponding power of
the standard deviation, including the degenerate zero step. -/
theorem integral_gaussianStep_norm_pow (v : ℝ≥0) (p : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ p ∂gaussianIncrement v) =
      (Real.sqrt (v : ℝ)) ^ p * ∫ z : ℂ, ‖z‖ ^ p ∂gaussianIncrement 1 := by
  let c := Real.sqrt (v : ℝ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcSq : c ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
  have hLaw : (gaussianIncrement 1).map (fun z : ℂ => c • z) = gaussianIncrement v := by
    rw [gaussianIncrement_map_real_smul 1 c, NNReal.coe_one, mul_one, hcSq] <;> simp
  have hm : Measurable (fun z : ℂ => c • z) :=
    (measurable_id : Measurable (fun z : ℂ => z)).const_smul c
  have hf : Measurable (fun z : ℂ => ‖z‖ ^ p) := measurable_id.norm.pow_const p
  rw [← hLaw, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow, integral_const_mul] <;> rfl

/-- Higher moments control the contribution of steps that leave a fixed
Taylor neighbourhood. -/
theorem integral_gaussianStep_norm_pow_large {v : ℝ≥0} {r : ℝ} (hr : 0 < r) (p j : ℕ) :
    (∫ z in {z : ℂ | r < ‖z‖}, ‖z‖ ^ p ∂gaussianIncrement v) ≤
      r⁻¹ ^ j *
        ((Real.sqrt (v : ℝ)) ^ (p + j) * ∫ z : ℂ, ‖z‖ ^ (p + j) ∂gaussianIncrement 1) := by
  let S := {z : ℂ | r < ‖z‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_id.norm
  have hLp := integrable_gaussianStep_norm_pow v p
  have hLp' := (integrable_gaussianStep_norm_pow v (p + j)).const_mul (r⁻¹ ^ j)
  rw [← integral_gaussianStep_norm_pow, ← integral_const_mul, ← integral_indicator hS]
  refine integral_mono (hLp.indicator hS) hLp' ?_
  intro z
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    change ‖z‖ ^ p ≤ r⁻¹ ^ j * ‖z‖ ^ (p + j)
    rw [pow_add]
    have hR : r ^ j ≤ ‖z‖ ^ j := pow_le_pow_left₀ hr.le hz.le _
    calc
      ‖z‖ ^ p = r⁻¹ ^ j * (‖z‖ ^ p * r ^ j) := by
        rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity)
  · rw [Set.indicator_of_notMem hz]
    change 0 ≤ r⁻¹ ^ j * ‖z‖ ^ (p + j)
    positivity

#print axioms integral_gaussianStep_norm_pow
#print axioms integral_gaussianStep_norm_pow_large

end BrownianWinding

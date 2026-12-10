import BrownianWinding.BackwardTestTaylor
import BrownianWinding.GaussianStepMoments
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

private theorem pow_le_inv_pow_mul_higher {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (p j : ℕ) :
    t ^ p ≤ r⁻¹ ^ j * t ^ (p + j) := by
  have hR : r ^ j ≤ t ^ j := pow_le_pow_left₀ hr.le hrt j
  have ht : 0 ≤ t := hr.le.trans hrt
  calc
    t ^ p = r⁻¹ ^ j * (t ^ p * r ^ j) := by
      rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, mul_one]
    _ ≤ _ := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (pow_nonneg ht p))
        (pow_nonneg (inv_nonneg.2 hr.le) j)

/-- Outside the Taylor chart, quartic growth dominates a polynomial of degree two. -/
theorem quadratic_tail_le_quartic {r t A L Q : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hQ : 0 ≤ Q) :
    A + L * t + Q * t ^ 2 ≤ (A * r⁻¹ ^ 4 + L * r⁻¹ ^ 3 + Q * r⁻¹ ^ 2) * t ^ 4 := by
  have h0 : 1 ≤ r⁻¹ ^ 4 * t ^ 4 := by simpa using pow_le_inv_pow_mul_higher hr hrt 0 4
  have h1 : t ≤ r⁻¹ ^ 3 * t ^ 4 := by simpa using pow_le_inv_pow_mul_higher hr hrt 1 3
  have h2 : t ^ 2 ≤ r⁻¹ ^ 2 * t ^ 4 := pow_le_inv_pow_mul_higher hr hrt 2 2
  calc
    _ = A * 1 + L * t + Q * t ^ 2 := by ring
    _ ≤ A * (r⁻¹ ^ 4 * t ^ 4) + L * (r⁻¹ ^ 3 * t ^ 4) + Q * (r⁻¹ ^ 2 * t ^ 4) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 hA) (mul_le_mul_of_nonneg_left h1 hL))
        (mul_le_mul_of_nonneg_left h2 hQ)
    _ = _ := by ring

/-- Averaging a local cubic Taylor error plus a rough quadratic bound outside
the chart leaves only the third and fourth Gaussian moments. -/
theorem norm_integral_gaussian_chart_residual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (v : ℝ≥0) {r T S A L Q : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) (hS : 0 ≤ S) (hA : 0 ≤ A) (hL : 0 ≤ L) (hQ : 0 ≤ Q)
    {F P : ℂ → E} (hF : Integrable F (gaussianIncrement v))
    (hP : Integrable P (gaussianIncrement v)) (hZero : (∫ d, P d ∂gaussianIncrement v) = 0)
    (hNear : ∀ d : ℂ, ‖d‖ ≤ r → ‖F d - P d‖ ≤ T * (v : ℝ) ^ 2 + S * ‖d‖ ^ 3)
    (hFar : ∀ d : ℂ, r < ‖d‖ → ‖F d - P d‖ ≤ A + L * ‖d‖ + Q * ‖d‖ ^ 2) :
    ‖∫ d, F d ∂gaussianIncrement v‖ ≤
      T * (v : ℝ) ^ 2 + S * ((Real.sqrt (v : ℝ)) ^ 3 * ∫ d, ‖d‖ ^ 3 ∂gaussianIncrement 1) +
        (A * r⁻¹ ^ 4 + L * r⁻¹ ^ 3 + Q * r⁻¹ ^ 2) *
          ((Real.sqrt (v : ℝ)) ^ 4 * ∫ d, ‖d‖ ^ 4 ∂gaussianIncrement 1) := by
  let μ := gaussianIncrement v
  let C := A * r⁻¹ ^ 4 + L * r⁻¹ ^ 3 + Q * r⁻¹ ^ 2
  let U (d : ℂ) := T * (v : ℝ) ^ 2 + S * ‖d‖ ^ 3 + C * ‖d‖ ^ 4
  haveI : IsGaussian μ := gaussianIncrement_isGaussian v
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h3 := (integrable_gaussianStep_norm_pow v 3).const_mul S
  have h4 := (integrable_gaussianStep_norm_pow v 4).const_mul C
  have hBase : Integrable (fun _ : ℂ => T * (v : ℝ) ^ 2) μ := integrable_const _
  have hU : Integrable U μ := (hBase.add h3).add h4
  have hAll (d : ℂ) : ‖F d - P d‖ ≤ U d := by
    by_cases hd : ‖d‖ ≤ r
    · exact (hNear d hd).trans (le_add_of_nonneg_right (mul_nonneg hC (by positivity)))
    · have hTail := (hFar d (lt_of_not_ge hd)).trans
        (quadratic_tail_le_quartic hr (le_of_not_ge hd) hA hL hQ)
      have hBase3 : 0 ≤ T * (v : ℝ) ^ 2 + S * ‖d‖ ^ 3 := by positivity
      exact hTail.trans (le_add_of_nonneg_left hBase3)
  have hErase : (∫ d, F d - P d ∂μ) = ∫ d, F d ∂μ := by
    rw [integral_sub hF hP, hZero, sub_zero]
  rw [← hErase]
  calc
    _ ≤ ∫ d, ‖F d - P d‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ d, U d ∂μ := integral_mono (hF.sub hP).norm hU hAll
    _ = _ := by
      dsimp only [U]
      have hOuter := integral_add (hBase.add h3) h4
      have hInner := integral_add hBase h3
      simp only [Pi.add_apply] at hOuter hInner
      rw [hOuter, hInner]
      simp only [integral_const, probReal_univ, one_smul, integral_const_mul, μ, C]
      rw [integral_gaussianStep_norm_pow v 3, integral_gaussianStep_norm_pow v 4]

/-- First order Taylor along a unit segment, including the quadratic remainder. -/
theorem unitSegment_taylor_order_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {C : ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (hC : ∀ u ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 f (Icc 0 1) u‖ ≤ C) :
    ‖f 1 - (f 0 + iteratedDerivWithin 1 f (Icc 0 1) 0)‖ ≤ C := by
  have h := taylor_mean_remainder_bound (n := 1) (a := (0 : ℝ)) (b := 1)
    (x := 1) (by norm_num) hf (by simp) hC
  norm_num [taylorWithinEval_succ] at h ⊢
  exact h

/-- Both expansions use the right endpoint of the time step. The backward time
segment consequently requires no mixed time-space Taylor coefficients. -/
theorem norm_step_sub_right_endpoint_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {left right moved time lin quad : E} {v A B : ℝ}
    (hTime : ‖left - (right - v • time)‖ ≤ A)
    (hSpace : ‖moved - (right + lin + (1 / 2 : ℝ) • quad)‖ ≤ B) :
    ‖(moved - left) - (v • time + lin + (1 / 2 : ℝ) • quad)‖ ≤ A + B := by
  have hEq : (moved - left) - (v • time + lin + (1 / 2 : ℝ) • quad) =
      (right - v • time - left) + (moved - (right + lin + (1 / 2 : ℝ) • quad)) := by abel
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add (by rwa [norm_sub_rev]) hSpace)

/-- Bounds on the directional derivatives of the time and spatial curves
give the local residual in the form needed by the Gaussian average. -/
theorem norm_step_sub_right_endpoint_taylor_of_derivatives
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ft fx : ℝ → E} {time lin quad : E} {v A B : ℝ}
    (hStart : ft 0 = fx 0) (ht : ContDiffOn ℝ 2 ft (Icc 0 1))
    (hx : ContDiffOn ℝ 3 fx (Icc 0 1))
    (hdt : iteratedDerivWithin 1 ft (Icc 0 1) 0 = -(v • time))
    (hdx : iteratedDerivWithin 1 fx (Icc 0 1) 0 = lin)
    (hdxx : iteratedDerivWithin 2 fx (Icc 0 1) 0 = quad)
    (htBound : ∀ u ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 ft (Icc 0 1) u‖ ≤ A)
    (hxBound : ∀ u ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 3 fx (Icc 0 1) u‖ ≤ 2 * B) :
    ‖(fx 1 - ft 1) - (v • time + lin + (1 / 2 : ℝ) • quad)‖ ≤ A + B := by
  have hTime := unitSegment_taylor_order_one ht htBound
  rw [hdt, ← sub_eq_add_neg, hStart] at hTime
  have hSpace := unitSegment_taylor_order_two hx hxBound
  rw [hdx, hdxx, mul_div_cancel_left₀ B (by norm_num : (2 : ℝ) ≠ 0)] at hSpace
  exact norm_step_sub_right_endpoint_taylor hTime hSpace

#print axioms norm_integral_gaussian_chart_residual
#print axioms norm_step_sub_right_endpoint_taylor_of_derivatives

end BrownianWinding

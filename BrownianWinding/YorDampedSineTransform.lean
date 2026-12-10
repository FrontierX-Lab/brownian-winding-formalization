import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set

private theorem integral_exp_mul_sin_Ioi {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * Real.sin (s * t)) = s / (s ^ 2 + a ^ 2) := by
  let z : ℂ := -(a : ℂ) + (s : ℂ) * Complex.I
  have hz : z.re < 0 := by simpa [z, Complex.mul_re] using neg_lt_zero.mpr ha
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have he := congrArg Complex.im (integral_exp_mul_complex_Ioi hz 0)
  change (∫ t in Ioi (0 : ℝ), Complex.exp (z * (t : ℂ))).im = _ at he
  have hIntegralIm : (∫ t in Ioi (0 : ℝ), Complex.exp (z * (t : ℂ))).im =
      ∫ t in Ioi (0 : ℝ), (Complex.exp (z * (t : ℂ))).im := by
    simpa only [RCLike.im_eq_complex_im] using (integral_im hi).symm
  rw [hIntegralIm] at he
  have hPoint (t : ℝ) :
      (Complex.exp (z * (t : ℂ))).im = Real.exp (-a * t) * Real.sin (s * t) := by
    rw [Complex.exp_im]
    have hr : (z * (t : ℂ)).re = -a * t := by simp [z, Complex.mul_re]
    have hi : (z * (t : ℂ)).im = s * t := by simp [z, Complex.mul_im]
    rw [hr, hi]
  calc
    _ = (-1 / z).im := by
      simpa only [RCLike.im_eq_complex_im, hPoint, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using he
    _ = _ := by
      rw [Complex.div_im]
      simp [z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, sq, add_comm] <;> ring

private theorem integrableOn_exp_mul_sin {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IntegrableOn (fun t => Real.exp (-a * t) * Real.sin (s * t)) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono' (by fun_prop) ?_
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)

/-- The angular sine term under positive exponential damping gives the two
Cauchy resolvents. Frequencies of either sign are permitted. -/
theorem yor_damped_sine_transform {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * Real.sin (Real.pi * t) * Real.cos (θ * t)) =
      (1 / 2 : ℝ) * ((Real.pi - θ) / ((Real.pi - θ) ^ 2 + a ^ 2) +
        (Real.pi + θ) / ((Real.pi + θ) ^ 2 + a ^ 2)) := by
  have hPoint (t : ℝ) :
      Real.exp (-a * t) * Real.sin (Real.pi * t) * Real.cos (θ * t) =
        (1 / 2 : ℝ) * (Real.exp (-a * t) * Real.sin ((Real.pi - θ) * t) +
          Real.exp (-a * t) * Real.sin ((Real.pi + θ) * t)) := by
    rw [sub_mul, add_mul, ← mul_add, ← Real.two_mul_sin_mul_cos]
    ring
  simp_rw [hPoint]
  rw [integral_const_mul, integral_add (integrableOn_exp_mul_sin ha _) (integrableOn_exp_mul_sin ha _),
    integral_exp_mul_sin_Ioi ha, integral_exp_mul_sin_Ioi ha]

#print axioms yor_damped_sine_transform

end BrownianWinding

import BrownianWinding.LoopBetaTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

namespace BrownianWinding

open MeasureTheory Set

theorem integrableOn_cosh_weight :
    IntegrableOn (fun s : ℝ => (1 + Real.cosh s)⁻¹) (Ioi 0) := by
  have hdom := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 2
  apply hdom.mono' (by fun_prop)
  apply (ae_restrict_iff' measurableSet_Ioi).2
  apply ae_of_all
  intro s _
  rw [Real.norm_of_nonneg (by positivity)]
  have h : Real.exp s ≤ 2 * (1 + Real.cosh s) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-s)]
  calc
    _ ≤ (Real.exp s / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = _ := by
      rw [neg_one_mul, Real.exp_neg]
      field_simp [Real.exp_ne_zero]

/-- The Cauchy resolvent is the cosine Laplace transform of an exponential. -/
theorem cauchy_resolvent_laplace {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * Real.cos (s * t)) = a / (s ^ 2 + a ^ 2) := by
  let z : ℂ := -(a : ℂ) + (s : ℂ) * Complex.I
  have hz : z.re < 0 := by simpa [z, Complex.mul_re] using neg_lt_zero.mpr ha
  have hInt := integrableOn_exp_mul_complex_Ioi hz 0
  have hC := integral_exp_mul_complex_Ioi hz 0
  have hRe := congrArg Complex.re hC
  change (∫ t in Ioi (0 : ℝ), Complex.exp (z * (t : ℂ))).re = _ at hRe
  have hIntegralRe : (∫ t in Ioi (0 : ℝ), Complex.exp (z * (t : ℂ))).re =
      ∫ t in Ioi (0 : ℝ), (Complex.exp (z * (t : ℂ))).re := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hInt).symm
  rw [hIntegralRe] at hRe
  have hPoint (t : ℝ) :
      (Complex.exp (z * (t : ℂ))).re = Real.exp (-a * t) * Real.cos (s * t) := by
    rw [Complex.exp_re]
    have hr : (z * (t : ℂ)).re = -a * t := by simp [z, Complex.mul_re]
    have hi : (z * (t : ℂ)).im = s * t := by simp [z, Complex.mul_im]
    rw [hr, hi]
  calc
    _ = (-1 / z).re := by
      simpa only [RCLike.re_eq_complex_re, hPoint, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using hRe
    _ = _ := by
      have hden : 0 < s ^ 2 + a ^ 2 := by positivity
      rw [Complex.div_re]
      simp [z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, sq, add_comm]

/-- A pair of Cauchy resolvents separated by 2π integrates exactly against
the hyperbolic weight in the rooted-loop winding formula. -/
theorem integral_cauchy_difference_cosh {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioi (0 : ℝ), (1 + Real.cosh s)⁻¹ *
      (a / (s ^ 2 + a ^ 2) - (a + 2 * Real.pi) / (s ^ 2 + (a + 2 * Real.pi) ^ 2))) =
      2 * Real.pi / (a + Real.pi) ^ 2 := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let b := a + 2 * Real.pi
  let w (s : ℝ) := (1 + Real.cosh s)⁻¹
  let F (p : ℝ × ℝ) := w p.1 * ((Real.exp (-a * p.2) - Real.exp (-b * p.2)) * Real.cos (p.1 * p.2))
  have hb : 0 < b := by dsimp [b]; positivity
  have hD : Integrable (fun p : ℝ × ℝ =>
      w p.1 * (Real.exp (-a * p.2) + Real.exp (-b * p.2))) (ν.prod ν) :=
    integrableOn_cosh_weight.mul_prod
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).add
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0))
  have hFM : Measurable F := by
    dsimp [F, w]
    fun_prop
  have hF : Integrable F (ν.prod ν) := by
    apply hD.mono' hFM.aestronglyMeasurable
    apply ae_of_all
    intro p
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ w p.1 by unfold w; positivity)]
    apply mul_le_mul_of_nonneg_left _ (by unfold w; positivity)
    calc
      _ ≤ |Real.exp (-a * p.2) - Real.exp (-b * p.2)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_one]
        simpa [abs_of_pos (Real.exp_pos _)] using
          abs_sub_le (Real.exp (-a * p.2)) 0 (Real.exp (-b * p.2))
  have hrow (s : ℝ) : (∫ t, F (s,t) ∂ν) =
      w s * (a / (s ^ 2 + a ^ 2) - b / (s ^ 2 + b ^ 2)) := by
    have hi (u : ℝ) (hu : 0 < u) : Integrable (fun t => Real.exp (-u * t) * Real.cos (s * t)) ν := by
      apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).mono' (by fun_prop)
      exact ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)
    change (∫ t, w s * ((Real.exp (-a * t) - Real.exp (-b * t)) * Real.cos (s * t)) ∂ν) = _
    simp_rw [sub_mul]
    rw [integral_const_mul, integral_sub (hi a ha) (hi b hb),
      show (∫ t, Real.exp (-a * t) * Real.cos (s * t) ∂ν) = a / (s ^ 2 + a ^ 2) from
        cauchy_resolvent_laplace ha s,
      show (∫ t, Real.exp (-b * t) * Real.cos (s * t) ∂ν) = b / (s ^ 2 + b ^ 2) from
        cauchy_resolvent_laplace hb s]
  have hcol (t : ℝ) (ht : 0 < t) : (∫ s, F (s,t) ∂ν) = 2 * Real.pi * (t * Real.exp (-(a + Real.pi) * t)) := by
    have hPoint (s : ℝ) : F (s,t) =
        (Real.exp (-a * t) - Real.exp (-b * t)) * (Real.cos (s * t) / (1 + Real.cosh s)) := by
      simp only [F, w, div_eq_mul_inv]
      ring
    simp_rw [hPoint]
    rw [integral_const_mul, show (∫ s, Real.cos (s * t) / (1 + Real.cosh s) ∂ν) =
      Real.pi * t / Real.sinh (Real.pi * t) from cosine_integral_inv_one_add_cosh ht]
    have hS : Real.sinh (Real.pi * t) ≠ 0 :=
      (Real.sinh_pos_iff.2 (mul_pos Real.pi_pos ht)).ne'
    rw [show Real.exp (-a * t) - Real.exp (-b * t) =
      2 * Real.exp (-(a + Real.pi) * t) * Real.sinh (Real.pi * t) by
        rw [Real.sinh_eq, show -a * t = -(a + Real.pi) * t + Real.pi * t by ring,
          show -b * t = -(a + Real.pi) * t + -(Real.pi * t) by dsimp [b]; ring,
          Real.exp_add, Real.exp_add]
        ring]
    field_simp [hS]
  have hSame : (∫ s, ∫ t, F (s,t) ∂ν ∂ν) = ∫ t, ∫ s, F (s,t) ∂ν ∂ν :=
    integral_integral_swap hF
  change (∫ s, w s * (a / (s ^ 2 + a ^ 2) - b / (s ^ 2 + b ^ 2)) ∂ν) = _
  simp_rw [← hrow]
  rw [hSame]
  have hCalc := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a + Real.pi)
    (by norm_num) (by positivity)
  calc
    _ = ∫ t in Ioi (0 : ℝ), 2 * Real.pi * (t * Real.exp (-(a + Real.pi) * t)) :=
      setIntegral_congr_fun measurableSet_Ioi hcol
    _ = _ := by
      rw [integral_const_mul]
      have hExact : (∫ t in Ioi (0 : ℝ), t * Real.exp (-(a + Real.pi) * t)) =
          1 / (a + Real.pi) ^ 2 := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
          Real.Gamma_two, mul_one, one_div, neg_mul, ← inv_pow] using hCalc
      rw [hExact, mul_one_div]

#print axioms cauchy_resolvent_laplace
#print axioms integral_cauchy_difference_cosh

end BrownianWinding

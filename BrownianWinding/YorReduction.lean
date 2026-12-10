import BrownianWinding.G2.YorKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace BrownianWinding

open MeasureTheory Set

private theorem besselWeight_integrableOn {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s : ℝ => Real.exp (-u * Real.cosh s)) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).mono'
  · exact (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt (show 0 < s from hs)
    have hcosh : s ≤ Real.cosh s := (Real.self_le_sinh_iff.mpr hs0).trans (by
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-s)])
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcosh (by linarith))

private theorem besselWeight_mul_yorIntegrable {u a : ℝ} (hu : 0 < u) (ha : a ≠ 0) :
    IntegrableOn (fun s : ℝ => Real.exp (-u * Real.cosh s) * (a / (s ^ 2 + a ^ 2))) (Ioi 0) := by
  apply ((besselWeight_integrableOn hu).mul_const (|a| / a ^ 2)).mono'
  · fun_prop
  · exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_div,
        abs_of_nonneg (by positivity : 0 ≤ s ^ 2 + a ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg a) (sq_pos_of_ne_zero ha)
          (by linarith [sq_nonneg s])) (Real.exp_pos _).le

/-- The two resolvents in Yor's notation combine to the rational kernel of
Proposition 2.1. -/
theorem yorResolvent_sub_eq_windingKernel {θ : ℝ} (s : ℝ)
    (hminus : θ - Real.pi ≠ 0) (hplus : θ + Real.pi ≠ 0) :
    (θ - Real.pi) / (s ^ 2 + (θ - Real.pi) ^ 2) -
        (θ + Real.pi) / (s ^ 2 + (θ + Real.pi) ^ 2) =
      (2 * Real.pi) * windingKernel θ s := by
  have hm : 0 < s ^ 2 + (θ - Real.pi) ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hminus)
  have hp : 0 < s ^ 2 + (θ + Real.pi) ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hplus)
  unfold windingKernel
  field_simp
  <;> ring

theorem yorPhi_sub_eq_two_kernel_integral {u θ : ℝ} (hu : 0 < u)
    (hminus : θ - Real.pi ≠ 0) (hplus : θ + Real.pi ≠ 0) :
    External.yorPhi u (θ - Real.pi) - External.yorPhi u (θ + Real.pi) =
      2 * ∫ s in Ioi (0 : ℝ), Real.exp (-u * Real.cosh s) * windingKernel θ s := by
  unfold External.yorPhi
  rw [← mul_sub, ← integral_sub (besselWeight_mul_yorIntegrable hu hminus)
    (besselWeight_mul_yorIntegrable hu hplus)]
  have hrewrite (s : ℝ) :
      Real.exp (-u * Real.cosh s) * ((θ - Real.pi) / (s ^ 2 + (θ - Real.pi) ^ 2)) -
          Real.exp (-u * Real.cosh s) * ((θ + Real.pi) / (s ^ 2 + (θ + Real.pi) ^ 2)) =
        (2 * Real.pi) * (Real.exp (-u * Real.cosh s) * windingKernel θ s) := by
    rw [← mul_sub, yorResolvent_sub_eq_windingKernel s hminus hplus]
    ring
  simp_rw [hrewrite, integral_const_mul]
  field_simp [Real.pi_ne_zero]
  <;> ring

end BrownianWinding

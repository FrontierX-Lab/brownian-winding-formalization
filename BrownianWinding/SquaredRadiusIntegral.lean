import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set

/-- The image of planar Lebesgue measure under squared radius is π times
the ordinary measure on the positive half-line. -/
theorem integral_squared_radius (f : ℝ → ℝ) :
    (∫ y : ℂ, f (‖y‖ ^ 2)) = Real.pi * ∫ u in Ioi (0 : ℝ), f u := by
  let π₀ := Real.pi
  have hRadial :
      (∫ y : ℂ, f (‖y‖ ^ 2)) = (2 * π₀) * (∫ r in Ioi (0 : ℝ), r * f (r ^ 2)) := by
    calc
      _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π₀) π₀, p.1 * f (p.1 ^ 2) := by
        rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
        simp_rw [Complex.norm_polarCoord_symm, smul_eq_mul, sq_abs, π₀]
      _ = (∫ r in Ioi (0 : ℝ), r * f (r ^ 2)) * ∫ _θ in Ioo (-π₀) π₀, (1 : ℝ) := by
        rw [← setIntegral_prod_mul]
        change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π₀) π₀, p.1 * f (p.1 ^ 2)
            ∂(volume : Measure ℝ).prod volume) = _
        simp only [mul_one]
      _ = _ := by
        have hNonneg : 0 ≤ π₀ := Real.pi_nonneg
        have hLen : volume.real (Ioo (-π₀) π₀) = π₀ - -π₀ := by
          simp [Measure.real, Real.volume_Ioo, hNonneg]
        simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
          hLen, smul_eq_mul, mul_one]
        ring
  have hImage : (fun r : ℝ => r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    constructor
    · rintro ⟨r, hr, rfl⟩
      change 0 < r at hr
      change 0 < r ^ 2
      exact pow_pos hr _
    · intro hu
      change 0 < u at hu
      exact ⟨Real.sqrt u, Real.sqrt_pos.2 hu, Real.sq_sqrt hu.le⟩
  have hDiff (r : ℝ) (_ : r ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun v : ℝ => v ^ 2) (2 * r) (Ioi 0) r := by
    convert ((hasDerivAt_id r).pow 2).hasDerivWithinAt using 1 <;> try norm_num
    funext v
    rfl
  have hInj : InjOn (fun r : ℝ => r ^ 2) (Ioi 0) := by
    intro r hr s hs he
    change 0 < r at hr
    change 0 < s at hs
    nlinarith
  have hSub : (∫ u in Ioi (0 : ℝ), f u) =
      2 * (∫ r in Ioi (0 : ℝ), r * f (r ^ 2)) := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), |2 * r| • f (r ^ 2) := by
        rw [← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDiff hInj f, hImage]
      _ = _ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
        change 0 < r at hr
        rw [abs_of_nonneg (by positivity), smul_eq_mul, mul_assoc]
  rw [hRadial, hSub]
  dsimp [π₀]
  ring

#print axioms integral_squared_radius

end BrownianWinding

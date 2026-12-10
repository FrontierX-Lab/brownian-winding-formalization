import BrownianWinding.GaussianHeatDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set
open scoped NNReal ENNReal

private theorem volume_ball_complex_ofReal (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball z r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  have hp : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [Complex.volume_ball, hp, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r)]

/-- A Gaussian displacement at a time at least `r²` lies in the radius-`r`
disk with probability bounded below by a constant times `r² / t`. -/
theorem gaussianIncrement_smallBall_lower {v : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hv : r ^ 2 ≤ (v : ℝ)) :
    ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ)) * r ^ 2 / (2 * (v : ℝ))) ≤
      gaussianIncrement v (Metric.ball 0 r) := by
  have hv' : 0 < (v : ℝ) := (sq_pos_of_pos hr).trans_le hv
  have h0 : v ≠ 0 := by exact_mod_cast hv'.ne'
  let c := Real.exp (-(1 / 2 : ℝ)) / (2 * Real.pi * (v : ℝ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hDensity : ∀ z ∈ Metric.ball (0 : ℂ) r, c ≤ planarGaussianDensity (v : ℝ) 0 z := by
    intro z hz
    have hzr : ‖z‖ < r := by simpa [Metric.mem_ball] using hz
    have hsq : ‖z‖ ^ 2 ≤ (v : ℝ) :=
      (pow_le_pow_left₀ (norm_nonneg _) hzr.le _).trans hv
    have hrate : -(1 / 2 : ℝ) ≤ -‖z‖ ^ 2 / (2 * (v : ℝ)) := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (v : ℝ))).2
      linarith
    simpa [c, planarGaussianDensity] using
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hrate) hp.le)
  rw [gaussianIncrement_density v h0, withDensity_apply _ Metric.isOpen_ball.measurableSet]
  calc
    _ = ∫⁻ _z in Metric.ball (0 : ℂ) r, ENNReal.ofReal c ∂volume := by
      rw [setLIntegral_const, volume_ball_complex_ofReal 0 hr.le, ← ENNReal.ofReal_mul hc]
      congr 1
      dsimp [c]
      field_simp [Real.pi_ne_zero, hv'.ne']
      <;> ring
    _ ≤ _ := setLIntegral_mono' Metric.isOpen_ball.measurableSet
      (fun z hz => ENNReal.ofReal_le_ofReal (hDensity z hz))

/-- For a ball around a nonzero point, the Gaussian density is bounded
uniformly over all positive times, as long as the ball is separated from zero. -/
theorem gaussianIncrement_smallBall_upper {v : ℝ≥0} (hv : v ≠ 0) {y : ℂ} (hy : y ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr_y : 4 * r ≤ ‖y‖) :
    gaussianIncrement v (Metric.ball y (2 * r)) ≤
      ENNReal.ofReal (16 * r ^ 2 / ‖y‖ ^ 2) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let a := (‖y‖ / 2) ^ 2 / (2 * (v : ℝ))
  let c := 4 / (Real.pi * ‖y‖ ^ 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hDensity : ∀ z ∈ Metric.ball y (2 * r), planarGaussianDensity (v : ℝ) 0 z ≤ c := by
    intro z hz
    have hdist : ‖y - z‖ < 2 * r := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz
    have htriangle := norm_add_le (y - z) z
    rw [sub_add_cancel] at htriangle
    have hnorm : ‖y‖ / 2 ≤ ‖z‖ := by linarith
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖y‖ / 2) hnorm 2
    have ha : -‖z‖ ^ 2 / (2 * (v : ℝ)) ≤ -a := by
      simpa [a, neg_div] using
        (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity : 0 ≤ 2 * (v : ℝ)))
    have hExp : a * Real.exp (-a) ≤ 1 :=
      (Real.mul_exp_neg_le_exp_neg_one a).trans (Real.exp_le_one_iff.mpr (by norm_num))
    calc
      _ ≤ Real.exp (-a) / (2 * Real.pi * (v : ℝ)) := by
        simpa [planarGaussianDensity] using
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ha) hp.le)
      _ = c * (a * Real.exp (-a)) := by
        dsimp [c, a]
        field_simp [Real.pi_ne_zero, hy'.ne', hv'.ne']
        <;> ring
      _ ≤ c := (mul_le_mul_of_nonneg_left hExp hc).trans_eq (mul_one _)
  rw [gaussianIncrement_density v hv, withDensity_apply _ Metric.isOpen_ball.measurableSet]
  calc
    _ ≤ ∫⁻ _z in Metric.ball y (2 * r), ENNReal.ofReal c ∂volume :=
      setLIntegral_mono' Metric.isOpen_ball.measurableSet
        (fun z hz => ENNReal.ofReal_le_ofReal (hDensity z hz))
    _ = _ := by
      rw [setLIntegral_const, volume_ball_complex_ofReal y (by positivity), ← ENNReal.ofReal_mul hc]
      congr 1
      dsimp [c]
      field_simp [Real.pi_ne_zero, hy'.ne']
      <;> ring

#print axioms gaussianIncrement_smallBall_lower
#print axioms gaussianIncrement_smallBall_upper

end BrownianWinding

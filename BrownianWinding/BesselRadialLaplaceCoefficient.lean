import BrownianWinding.G2.LiftedDensityAnalytic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace BrownianWinding

open MeasureTheory Set

private theorem besselRadial_eq_series {d s b α : ℝ} (hd : 0 < d) (hs : 0 < s) :
    s ^ α * besselIFirst α (2 * d * s) * Real.exp (-(b * s ^ 2)) =
      d ^ α * ∑' j : ℕ, (d ^ 2) ^ j /
        ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + α + 1)) *
          ((s ^ 2) ^ ((j : ℝ) + α) * Real.exp (-(b * s ^ 2))) := by
  rw [besselIFirst, ← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_left]
  apply tsum_congr
  intro j
  have hD : d ^ (2 * (j : ℝ) + α) = (d ^ 2) ^ j * d ^ α := by
    rw [Real.rpow_add hd, Real.rpow_mul hd.le, Real.rpow_two, Real.rpow_natCast]
  have hS : (s ^ 2) ^ ((j : ℝ) + α) = s ^ (2 * (j : ℝ) + α) * s ^ α := by
    rw [← Real.rpow_two s, ← Real.rpow_mul hs.le,
      show (2 : ℝ) * ((j : ℝ) + α) = 2 * (j : ℝ) + α + α by ring, Real.rpow_add hs]
  rw [show 2 * d * s / 2 = d * s by ring, Real.mul_rpow hd.le hs.le, hD, hS]
  ring

/-- Substitute the squared radius into the exact positive Bessel series. -/
theorem integral_besselRadial_laplace {d b α : ℝ} (hd : 0 < d) (hb : 0 < b) (hα : 0 ≤ α) :
    (∫ s in Ioi (0 : ℝ), s *
        (s ^ α * besselIFirst α (2 * d * s) * Real.exp (-(b * s ^ 2)))) =
      (d ^ α / 2) * ((1 / b) ^ (α + 1) * Real.exp (d ^ 2 / b)) := by
  let F (u : ℝ) := ∑' j : ℕ, (d ^ 2) ^ j /
    ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + α + 1)) *
      (u ^ ((j : ℝ) + α) * Real.exp (-(b * u)))
  have hSub : (∫ s in Ioi (0 : ℝ), (2 : ℝ) * (s * F (s ^ 2))) = ∫ u in Ioi (0 : ℝ), F u := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul, mul_assoc]
      using (integral_comp_rpow_Ioi_of_pos (g := F) (by norm_num : 0 < (2 : ℝ)))
  rw [integral_const_mul] at hSub
  have hExpr : (∫ u in Ioi (0 : ℝ), F u) = (1 / b) ^ (α + 1) * Real.exp (d ^ 2 / b) :=
    integral_bessel_laplace_series hα (sq_pos_of_pos hd) hb
  calc
    _ = ∫ s in Ioi (0 : ℝ), d ^ α * (s * F (s ^ 2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hsPos : 0 < s := mem_Ioi.mp hs
      dsimp only
      rw [besselRadial_eq_series hd hsPos]
      exact mul_left_comm _ _ _
    _ = _ := by rw [integral_const_mul, ← hExpr, ← hSub]; ring

/-- The ordinary radial transform of the polar Bessel coefficient has the
same exact normalization as the stochastic backward test. -/
theorem integral_besselRadial_backward_test {h r q α : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hq : 0 < q) (hα : 0 ≤ α) :
    (∫ s in Ioi (0 : ℝ), s ^ α * Real.exp (-(q * s ^ 2)) *
      (s / h * Real.exp (-(r ^ 2 + s ^ 2) / (2 * h)) * besselIFirst α (r * s / h))) =
      r ^ α * (1 / (1 + 2 * h * q)) ^ (α + 1) *
        Real.exp (-q * r ^ 2 / (1 + 2 * h * q)) := by
  let d := r / (2 * h)
  let b := q + 1 / (2 * h)
  let C := Real.exp (-r ^ 2 / (2 * h)) / h
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hNorm := besselLaplace_normalization (α := α) hh hr hq
  dsimp only at hNorm
  calc
    _ = ∫ s in Ioi (0 : ℝ), C * (s *
        (s ^ α * besselIFirst α (2 * d * s) * Real.exp (-(b * s ^ 2)))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      have hu : r * s / h = 2 * d * s := by dsimp [d]; ring
      have he : -(q * s ^ 2) + -(r ^ 2 + s ^ 2) / (2 * h) = -r ^ 2 / (2 * h) + -(b * s ^ 2) := by
        dsimp [b]; ring
      dsimp only
      rw [hu]
      dsimp only [C]
      rw [show s ^ α * Real.exp (-(q * s ^ 2)) * (s / h * Real.exp (-(r ^ 2 + s ^ 2) / (2 * h)) *
          besselIFirst α (2 * d * s)) = (s / h * s ^ α * besselIFirst α (2 * d * s)) *
          (Real.exp (-(q * s ^ 2)) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * h))) by ring,
        ← Real.exp_add, he, Real.exp_add]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_besselRadial_laplace hd hb hα]
      calc
        _ = d ^ α * Real.exp (-r ^ 2 / (2 * h)) / (2 * h) *
            ((1 / b) ^ (α + 1) * Real.exp (d ^ 2 / b)) := by
          dsimp [C]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ = _ := hNorm

#print axioms integral_besselRadial_backward_test

end BrownianWinding

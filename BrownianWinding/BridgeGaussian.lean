import BrownianWinding.BridgeKernel
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section

open MeasureTheory Set

namespace BrownianWinding

/-- The planar heat kernel is normalized against Lebesgue area. -/
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) (x : ℂ) :
    (∫ y : ℂ, heatKernel t x y) = 1 := by
  let b := (2 * t)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hGaussian : (∫ y : ℂ, Real.exp (-b * ‖y‖ ^ 2)) = Real.pi / b := by
    have h2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0),
        Real.Gamma_one, mul_one]
    have h := Complex.integral_exp_neg_mul_rpow (show (1 : ℝ) ≤ 2 by norm_num) hb
    rw [show (-2 : ℝ) / 2 = -1 by norm_num, show (2 : ℝ) / 2 + 1 = 2 by norm_num] at h
    simpa only [Real.rpow_two, Real.rpow_neg_one, h2, mul_one, div_eq_mul_inv] using h
  simp_rw [heatKernel, integral_const_mul]
  have htr : (∫ y : ℂ, Real.exp (-‖x - y‖ ^ 2 / (2 * t))) = Real.pi / b := by
    calc
      _ = ∫ y : ℂ, Real.exp (-b * ‖y - x‖ ^ 2) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [norm_sub_rev x y]
        dsimp [b]
        ring_nf
      _ = _ := by rw [integral_sub_right_eq_self (fun y : ℂ => Real.exp (-b * ‖y‖ ^ 2)), hGaussian]
  rw [htr]
  dsimp [b]
  field_simp <;> ring

/-- Completing the square in the two-endpoint bridge density. -/
theorem heatKernel_bridge_factorization {h s : ℝ} (hs : 0 < s) (hsh : s < h)
    (x z y : ℂ) :
    heatKernel s x y * heatKernel (h - s) y z / heatKernel h x z =
      heatKernel (s * (h - s) / h) (((h - s) / h) • x + (s / h) • z) y := by
  have hh : 0 < h := hs.trans hsh
  have hrem : 0 < h - s := sub_pos.mpr hsh
  have hvar : 0 < s * (h - s) / h := by positivity
  have hp := Real.pi_pos
  have hpow :
      -‖x - y‖ ^ 2 / (2 * s) + -‖y - z‖ ^ 2 / (2 * (h - s)) - (-‖x - z‖ ^ 2 / (2 * h)) =
      -‖((h - s) / h) • x + (s / h) • z - y‖ ^ 2 / (2 * (s * (h - s) / h)) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    field_simp
    <;> ring
  have hconst : (2 * Real.pi * s)⁻¹ * (2 * Real.pi * (h - s))⁻¹ / (2 * Real.pi * h)⁻¹ =
      (2 * Real.pi * (s * (h - s) / h))⁻¹ := by
    field_simp
    <;> ring
  unfold heatKernel
  calc
    _ = ((2 * Real.pi * s)⁻¹ * (2 * Real.pi * (h - s))⁻¹ / (2 * Real.pi * h)⁻¹) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * s) + -‖y - z‖ ^ 2 / (2 * (h - s)) -
          (-‖x - z‖ ^ 2 / (2 * h))) := by
      rw [Real.exp_sub, Real.exp_add]
      ring
    _ = _ := by rw [hconst, hpow]

end BrownianWinding

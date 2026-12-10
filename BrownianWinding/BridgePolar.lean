import BrownianWinding.BridgeKernel
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

open MeasureTheory Set

namespace BrownianWinding

/-- The integrable radial envelope for powers of the logarithmic endpoint singularity. -/
def reciprocalDiskProfile (a : ℝ) (w : ℂ) : ℝ :=
  if ‖w‖ < a then a / ‖w‖ else 0

theorem reciprocalDiskProfile_nonneg {a : ℝ} (ha : 0 ≤ a) (w : ℂ) :
    0 ≤ reciprocalDiskProfile a w := by
  unfold reciprocalDiskProfile
  split <;> positivity

/-- The exact planar area integral of the reciprocal-distance profile cut off at radius `a`. -/
theorem integral_reciprocalDiskProfile {a : ℝ} (ha : 0 < a) (v : ℂ) :
    (∫ y : ℂ, reciprocalDiskProfile a (y - v)) = 2 * Real.pi * a ^ 2 := by
  rw [integral_sub_right_eq_self (reciprocalDiskProfile a)]
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hrad : (∫ r : ℝ in Ioi (0 : ℝ), (Iio a).indicator (fun _ => a) r) = a ^ 2 := by
    rw [setIntegral_indicator measurableSet_Iio]
    change (∫ r in Ioo (0 : ℝ) a, a) = a ^ 2
    simp [Measure.real, Real.volume_Ioo, ha.le]
    ring
  have hang : (∫ _ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    simp [Measure.real, Real.volume_Ioo, Real.pi_nonneg, show -Real.pi ≤ Real.pi by linarith [Real.pi_nonneg]]
    ring
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (Iio a).indicator (fun _ => a) p.1 * (1 : ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hr : 0 < p.1 := hp.1
      dsimp only
      rw [smul_eq_mul, reciprocalDiskProfile, Complex.norm_polarCoord_symm, abs_of_pos hr]
      by_cases hpa : p.1 < a
      · simp [hpa, mul_div_cancel₀ _ hr.ne', mul_div_assoc', mul_comm p.1 a]
      · simp [hpa]
    _ = _ := by
      change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (Iio a).indicator (fun _ => a) p.1 * (1 : ℝ) ∂((volume : Measure ℝ).prod volume)) = _
      rw [setIntegral_prod_mul ((Iio a).indicator (fun _ : ℝ => a)) (fun _ : ℝ => (1 : ℝ))
        (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi), hrad, hang]
      ring

theorem integrable_reciprocalDiskProfile {a : ℝ} (ha : 0 < a) (v : ℂ) :
    Integrable (fun y : ℂ => reciprocalDiskProfile a (y - v)) := by
  by_cases h : Integrable (fun y : ℂ => reciprocalDiskProfile a (y - v))
  · exact h
  · exfalso
    have hv := integral_reciprocalDiskProfile ha v
    rw [integral_undef h] at hv
    exact (ne_of_gt (show 0 < 2 * Real.pi * a ^ 2 by positivity)) hv.symm

/-- The logarithmic singularity is dominated by the reciprocal-distance profile. -/
theorem logPlus_ratio_le_profile {a : ℝ} (ha : 0 < a) (w : ℂ) :
    logPlus (a / ‖w‖) ≤ reciprocalDiskProfile a w := by
  by_cases hz : w = 0
  · subst w
    simp [logPlus, reciprocalDiskProfile]
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hz
  by_cases hd : ‖w‖ < a
  · rw [reciprocalDiskProfile, if_pos hd, logPlus]
    have ht := Real.log_le_sub_one_of_pos (div_pos ha hr)
    exact max_le (by positivity) (le_trans ht (by linarith))
  · rw [reciprocalDiskProfile, if_neg hd, logPlus]
    exact max_le le_rfl (Real.log_nonpos (by positivity) ((div_le_one hr).2 (not_lt.mp hd)))

/-- A single reciprocal-distance profile dominates both logarithmic powers in Lemma 3.3. -/
theorem logPlus_square_cube_le_profile {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (logPlus (a / ‖w‖)) ^ 2 + (logPlus (a / ‖w‖)) ^ 3 ≤ 31 * reciprocalDiskProfile a w := by
  by_cases hz : w = 0
  · subst w
    simp [logPlus, reciprocalDiskProfile]
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hz
  by_cases hd : ‖w‖ < a
  · have hratio : 1 ≤ a / ‖w‖ := (one_le_div hr).2 hd.le
    let t := Real.log (a / ‖w‖)
    have ht : 0 ≤ t := Real.log_nonneg hratio
    rw [reciprocalDiskProfile, if_pos hd, logPlus, max_eq_right (Real.log_nonneg hratio)]
    change t ^ 2 + t ^ 3 ≤ 31 * (a / ‖w‖)
    have hE := Real.exp_log (div_pos ha hr)
    change Real.exp t = a / ‖w‖ at hE
    have hb₂ : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have hb₃ : t / 3 ≤ Real.exp (t / 3) := by linarith [Real.add_one_le_exp (t / 3)]
    have hs₂ : (t / 2)^2 ≤ Real.exp (t / 2)^2 := by gcongr
    have hs₃ : (t / 3)^3 ≤ Real.exp (t / 3)^3 := by gcongr
    have he₂ : Real.exp (t / 2)^2 = Real.exp t := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have he₃ : Real.exp (t / 3)^3 = Real.exp t := by
      rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [he₂, hE] at hs₂
    rw [he₃, hE] at hs₃
    nlinarith only [hs₂, hs₃]
  · have hlog := Real.log_nonpos (by positivity : 0 ≤ a / ‖w‖) ((div_le_one hr).2 (not_lt.mp hd))
    simp [logPlus, max_eq_left hlog, reciprocalDiskProfile, hd]

/-- Logarithmic mass on a measurable subset of finite positive area. -/
theorem integral_logPlus_ratio_on_set {a : ℝ} (ha : 0 < a) (v : ℂ) (E : Set ℂ)
    (hzero : volume E ≠ 0) (hfinite : volume E ≠ ⊤) :
    (∫ y in E, logPlus (a / ‖y - v‖)) ≤
      2 * (volume E).toReal * (1 + logPlus (Real.pi * a ^ 2 / (volume E).toReal)) := by
  let α := (volume E).toReal
  have hα : 0 < α := ENNReal.toReal_pos hzero hfinite
  let L := logPlus (Real.pi * a ^ 2 / α) / 2
  have hlog : 0 ≤ logPlus (Real.pi * a ^ 2 / α) := le_max_left _ _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let b := a * Real.exp (-L)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbound (y : ℂ) : logPlus (a / ‖y - v‖) ≤ L + reciprocalDiskProfile b (y - v) := by
    by_cases hy : y = v
    · subst y
      simpa [logPlus, reciprocalDiskProfile] using hL
    have hnorm : 0 < ‖y - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have hdiv : 0 < b / ‖y - v‖ := div_pos hb hnorm
    have hre : a / ‖y - v‖ = Real.exp L * (b / ‖y - v‖) := by
      dsimp [b]
      rw [Real.exp_neg]
      field_simp <;> ring
    have hmid : logPlus (a / ‖y - v‖) ≤ L + logPlus (b / ‖y - v‖) := by
      rw [hre, logPlus, Real.log_mul (Real.exp_pos L).ne' hdiv.ne', Real.log_exp]
      exact max_le (add_nonneg hL (le_max_left _ _))
        (add_le_add (le_rfl : L ≤ L) (le_max_right _ _))
    exact hmid.trans (add_le_add (le_rfl : L ≤ L) (logPlus_ratio_le_profile hb _))
  have harea : Real.pi * b ^ 2 ≤ α := by
    have harg : 0 < Real.pi * a ^ 2 / α := by positivity
    have hle : Real.log (Real.pi * a ^ 2 / α) ≤ 2 * L := by
      dsimp [L, logPlus]
      linarith only [le_max_right 0 (Real.log (Real.pi * a ^ 2 / α))]
    have hexp := (div_le_iff₀ hα).1 ((Real.log_le_iff_le_exp harg).1 hle)
    have hscale : Real.pi * b ^ 2 * Real.exp (2 * L) ≤ α * Real.exp (2 * L) := by
      calc
        _ = Real.pi * a ^ 2 := by
          dsimp [b]
          rw [show 2 * L = L + L by ring, Real.exp_add, Real.exp_neg]
          field_simp <;> ring
        _ ≤ _ := by simpa only [mul_comm] using hexp
    exact le_of_not_gt fun hgt => (not_lt_of_ge hscale) (mul_lt_mul_of_pos_right hgt (Real.exp_pos _))
  have hconst : IntegrableOn (fun _ : ℂ => L) E := integrableOn_const hfinite
  have hbint := integrable_reciprocalDiskProfile hb v
  have hg : IntegrableOn (fun y => L + reciprocalDiskProfile b (y - v)) E :=
    hconst.add hbint.integrableOn
  have htail : (∫ y in E, reciprocalDiskProfile b (y - v)) ≤ 2 * α := by
    calc
      _ ≤ ∫ y : ℂ, reciprocalDiskProfile b (y - v) :=
        setIntegral_le_integral hbint (ae_of_all _ fun y => reciprocalDiskProfile_nonneg hb.le (y - v))
      _ = 2 * Real.pi * b ^ 2 := integral_reciprocalDiskProfile hb v
      _ ≤ _ := by linarith only [harea]
  calc
    _ ≤ ∫ y in E, L + reciprocalDiskProfile b (y - v) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_left _ _) hg (ae_of_all _ hbound)
    _ = α * L + ∫ y in E, reciprocalDiskProfile b (y - v) := by
      rw [integral_add hconst hbint.integrableOn, integral_const, measureReal_restrict_apply_univ]
      rfl
    _ ≤ 2 * α * (1 + logPlus (Real.pi * a ^ 2 / α)) := by
      dsimp [L]
      nlinarith only [htail, mul_nonneg hα.le hlog]

end BrownianWinding

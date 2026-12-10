import BrownianWinding.BridgePolar
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal

private theorem integrable_disk_log {a : ℝ} (ha : 0 < a) (v : ℂ) :
    Integrable (fun y : ℂ => logPlus (a / ‖y - v‖)) := by
  apply (integrable_reciprocalDiskProfile ha v).mono'
  · unfold logPlus
    have hm : Measurable (fun y : ℂ => max 0 (Real.log (a / ‖y - v‖))) := by fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ logPlus (a / ‖y - v‖) from le_max_left _ _)]
    exact logPlus_ratio_le_profile ha (y - v)

/-- Exact planar integral of a logarithm cut off at radius a. -/
theorem integral_disk_log {a : ℝ} (ha : 0 < a) (v : ℂ) :
    (∫ y : ℂ, logPlus (a / ‖y - v‖)) = Real.pi * a ^ 2 / 2 := by
  let f (y : ℂ) := logPlus (a / ‖y - v‖)
  have hf := integrable_disk_log ha v
  have hF : 0 ≤ᵐ[(volume : Measure ℂ)] f := ae_of_all _
    fun _ => le_max_left _ _
  have hEvent (t : ℝ) (ht : 0 < t) : {y | t < f y} =
      Metric.ball v (a * Real.exp (-t)) \ {v} := by
    ext y
    change t < logPlus (a / ‖y - v‖) ↔ _ ∧ y ≠ v
    by_cases hy : y = v
    · subst y
      simp [logPlus, not_lt_of_ge ht.le]
    · have hD : 0 < ‖y - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
      rw [logPlus, lt_max_iff, or_iff_right (not_lt_of_ge ht.le),
        Real.lt_log_iff_exp_lt (div_pos ha hD), lt_div_iff₀ hD]
      simp only [Metric.mem_ball, dist_eq_norm, Real.exp_neg, ← div_eq_mul_inv,
        lt_div_iff₀ (Real.exp_pos t)]
      exact ⟨fun h => ⟨by simpa only [mul_comm] using h, hy⟩,
        fun h => by simpa only [mul_comm] using h.1⟩
  calc
    _ = ∫ t in Ioi (0 : ℝ), (volume : Measure ℂ).real {y | t < f y} :=
      hf.integral_eq_integral_meas_lt hF
    _ = ∫ t in Ioi (0 : ℝ), (Real.pi * a ^ 2) * Real.exp ((-2 : ℝ) * t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change ((volume : Measure ℂ) {y | t < f y}).toReal = _
      rw [hEvent t ht, measure_sdiff_null (measure_singleton v),
        Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity)]
      simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
      rw [show (-2 : ℝ) * t = -t + -t by ring, Real.exp_add]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
      norm_num
      ring

/-- Sharp logarithmic mass on a set of finite positive area. -/
private theorem integral_logPlus_ratio_on_set_sharp_pos {a : ℝ} (ha : 0 < a) (v : ℂ) (E : Set ℂ)
    (hzero : volume E ≠ 0) (hfinite : volume E ≠ ⊤) :
    (∫ y in E, logPlus (a / ‖y - v‖)) ≤
      (volume E).toReal / 2 * (1 + logPlus (Real.pi * a ^ 2 / (volume E).toReal)) := by
  let α := (volume E).toReal
  have hα : 0 < α := ENNReal.toReal_pos hzero hfinite
  let L := logPlus (Real.pi * a ^ 2 / α) / 2
  have hlog : 0 ≤ logPlus (Real.pi * a ^ 2 / α) := le_max_left _ _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let b := a * Real.exp (-L)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbound (y : ℂ) : logPlus (a / ‖y - v‖) ≤ L + logPlus (b / ‖y - v‖) := by
    by_cases hy : y = v
    · subst y
      simpa [logPlus] using hL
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
    exact hmid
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
  have hbint := integrable_disk_log hb v
  have hg : IntegrableOn (fun y => L + logPlus (b / ‖y - v‖)) E :=
    hconst.add hbint.integrableOn
  have htail : (∫ y in E, logPlus (b / ‖y - v‖)) ≤ α / 2 := by
    calc
      _ ≤ ∫ y : ℂ, logPlus (b / ‖y - v‖) :=
        setIntegral_le_integral hbint (ae_of_all _ fun y => le_max_left _ _)
      _ = Real.pi * b ^ 2 / 2 := integral_disk_log hb v
      _ ≤ _ := by linarith only [harea]
  calc
    _ ≤ ∫ y in E, L + logPlus (b / ‖y - v‖) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_left _ _) hg (ae_of_all _ hbound)
    _ = α * L + ∫ y in E, logPlus (b / ‖y - v‖) := by
      rw [integral_add hconst hbint.integrableOn, integral_const, measureReal_restrict_apply_univ]
      rfl
    _ ≤ α / 2 * (1 + logPlus (Real.pi * a ^ 2 / α)) := by
      dsimp [L]
      nlinarith only [htail, mul_nonneg hα.le hlog]


/-- The exact logarithmic small-set estimate of §3, including sets of zero area. -/
theorem integral_logPlus_ratio_on_set_sharp {a : ℝ} (ha : 0 < a) (v : ℂ) (E : Set ℂ)
    (hfinite : volume E ≠ ∞) :
    (∫ y in E, logPlus (a / ‖y - v‖)) ≤
      (volume E).toReal / 2 * (1 + logPlus (Real.pi * a ^ 2 / (volume E).toReal)) := by
  by_cases hzero : volume E = 0
  · rw [Measure.restrict_eq_zero.mpr hzero]
    simp [hzero]
  · exact integral_logPlus_ratio_on_set_sharp_pos ha v E hzero hfinite

#print axioms integral_disk_log
#print axioms integral_logPlus_ratio_on_set_sharp

end BrownianWinding

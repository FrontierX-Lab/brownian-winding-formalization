import BrownianWinding.GaussianWalkCore
import BrownianWinding.GaussianHeatDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal

theorem measurable_inverseSquareTest : Measurable inverseSquareTest := by
  unfold inverseSquareTest
  refine Measurable.ite ?_ measurable_const (by fun_prop)
  exact isClosed_singleton.measurableSet

theorem inverseSquareTest_nonneg (z : ℂ) : 0 ≤ inverseSquareTest z := by
  unfold inverseSquareTest
  split
  · norm_num
  · exact le_min zero_le_one (by positivity)

theorem inverseSquareTest_le_one (z : ℂ) : inverseSquareTest z ≤ 1 := by
  unfold inverseSquareTest
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- The uniform planar Gaussian disk probability needed in the walk potential. -/
theorem planarGaussian_closedBall_real_le {P : Measure ℂ} {s : ℝ} (hs : 0 < s)
    (x y : ℂ)
    (hP : P = volume.withDensity (fun z => ENNReal.ofReal (planarGaussianDensity s x z)))
    {r : ℝ} (hr : 0 ≤ r) :
    P.real (Metric.closedBall y r) ≤ r ^ 2 / (2 * s) := by
  let c : ℝ := (2 * Real.pi * s)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD (z : ℂ) : planarGaussianDensity s x z ≤ c := by
    have hex : Real.exp (-‖x - z‖ ^ 2 / (2 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    unfold planarGaussianDensity
    change Real.exp (-‖x - z‖ ^ 2 / (2 * s)) / (2 * Real.pi * s) ≤ _
    exact (div_le_div_of_nonneg_right hex (by positivity : 0 ≤ 2 * Real.pi * s)).trans_eq (one_div _)
  have hb : P (Metric.closedBall y r) ≤ ENNReal.ofReal c * volume (Metric.closedBall y r) := by
    rw [hP, withDensity_apply _ Metric.isClosed_closedBall.measurableSet,
      ← Measure.restrict_apply_univ, ← lintegral_const]
    exact lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hD z))
  have hb' : ENNReal.ofReal c * volume (Metric.closedBall y r) ≠ ∞ := by
    rw [Complex.volume_closedBall]
    finiteness
  change (P (Metric.closedBall y r)).toReal ≤ _
  refine (ENNReal.toReal_mono hb' hb).trans_eq ?_
  rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hr]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  dsimp [c]
  field_simp [Real.pi_ne_zero, hs.ne']

private theorem inverseSquare_superlevel_subset (y : ℂ) {t : ℝ} (ht : 0 < t) :
    {z : ℂ | t ≤ inverseSquareTest (z - y)} ⊆ Metric.closedBall y (Real.sqrt (1 / t)) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_cases hzy : z = y
  · subst z
    simp
  · have hn : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
    have ht' : t ≤ 1 / ‖z - y‖ ^ 2 := by
      change t ≤ inverseSquareTest (z - y) at hz
      rw [inverseSquareTest, if_neg (sub_ne_zero.mpr hzy)] at hz
      exact hz.trans (min_le_right _ _)
    apply Real.le_sqrt_of_sq_le
    have hm := (le_div_iff₀ (pow_pos hn _)).mp ht'
    apply (le_div_iff₀ ht).mpr
    simpa only [mul_comm] using hm

/-- The capped inverse-square occupation test has the one-time layer-cake
bound `(1 + log (2s)) / (2s)`. -/
theorem planarGaussian_inverseSquare_integral_le {P : Measure ℂ} [IsProbabilityMeasure P]
    {s : ℝ} (hs : 1 ≤ s) (x y : ℂ)
    (hP : P = volume.withDensity (fun z => ENNReal.ofReal (planarGaussianDensity s x z))) :
    (∫ z, inverseSquareTest (z - y) ∂P) ≤ (1 + Real.log (2 * s)) / (2 * s) := by
  let f (z : ℂ) := inverseSquareTest (z - y)
  have hf_meas : Measurable f := measurable_inverseSquareTest.comp (measurable_id.sub measurable_const)
  have hf₀ : ∀ z, 0 ≤ f z := fun z => inverseSquareTest_nonneg (z - y)
  have hf₁ : ∀ z, f z ≤ 1 := fun z => inverseSquareTest_le_one (z - y)
  have hf : Integrable f P := by
    apply (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa only [Real.norm_of_nonneg (hf₀ z)] using hf₁ z
  let c : ℝ := (2 * s)⁻¹
  have hs₀ : 0 < s := by linarith
  have hc₀ : 0 < c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := by
    dsimp [c]
    exact inv_le_one_of_one_le₀ (by linarith)
  let H (t : ℝ) := P.real {z | t ≤ f z}
  have hH₁ (t : ℝ) : H t ≤ 1 := by
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
  have hH_c (t : ℝ) (ht : 0 < t) : H t ≤ c / t := by
    calc
      _ ≤ P.real (Metric.closedBall y (Real.sqrt (1 / t))) :=
        measureReal_mono (inverseSquare_superlevel_subset y ht)
      _ ≤ (Real.sqrt (1 / t)) ^ 2 / (2 * s) :=
        planarGaussian_closedBall_real_le hs₀ x y hP (Real.sqrt_nonneg _)
      _ = c / t := by
        rw [Real.sq_sqrt (by positivity)]
        dsimp [c]
        ring
  have hMeas : Measurable H := by
    apply Measurable.ennreal_toReal
    exact Antitone.measurable (fun _ _ ht => measure_mono (fun z hz => ht.trans hz))
  have hI (a b : ℝ) : IntervalIntegrable H volume a b := by
    apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hMeas.aestronglyMeasurable
    exact ae_of_all _ fun t => by
      have hh : 0 ≤ H t := ENNReal.toReal_nonneg
      simpa only [Real.norm_of_nonneg hh] using hH₁ t
  have htop : IntervalIntegrable (fun t : ℝ => c * t⁻¹) volume c 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply continuousOn_id.inv₀
    intro t ht
    rw [uIcc_of_le hc₁] at ht
    exact ne_of_gt (hc₀.trans_le ht.1)
  rw [hf.integral_eq_integral_Ioc_meas_le (ae_of_all _ hf₀) (ae_of_all _ hf₁)]
  change (∫ t in Ioc (0 : ℝ) 1, H t) ≤ _
  have hbotL : (∫ t in (0 : ℝ)..c, H t) ≤ ∫ _t in (0 : ℝ)..c, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hc₀.le (hI 0 c) (continuous_const.intervalIntegrable 0 c)
      (fun t _ => hH₁ t)
  have htopL : (∫ t in c..(1 : ℝ), H t) ≤ ∫ t in c..(1 : ℝ), c * t⁻¹ := by
    apply intervalIntegral.integral_mono_on hc₁ (hI c 1) htop
    intro t ht
    rw [← div_eq_mul_inv]
    exact hH_c t (hc₀.trans_le ht.1)
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 c) (hI c 1)]
  refine (add_le_add hbotL htopL).trans_eq ?_
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hc₀ (by norm_num : (0 : ℝ) < 1)]
  simp only [sub_zero, smul_eq_mul, mul_one]
  dsimp [c]
  simp only [one_div, inv_inv, div_eq_mul_inv]
  ring

#print axioms planarGaussian_closedBall_real_le
#print axioms planarGaussian_inverseSquare_integral_le

end BrownianWinding

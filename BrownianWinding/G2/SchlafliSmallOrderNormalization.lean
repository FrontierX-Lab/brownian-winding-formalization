import BrownianWinding.G2.LiftedDensityAnalytic
import BrownianWinding.G2.SchlafliRayAtZero
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped Topology

/-- The circular term appearing in the Schläfli integral. -/
noncomputable def schlafliCircle (ν u : ℝ) : ℝ :=
  ∫ θ in 0..Real.pi, Real.exp (u * Real.cos θ) * Real.cos (ν * θ)

/-- The combination whose modified Bessel differential equation has no boundary source. -/
noncomputable def schlafliI (ν u : ℝ) : ℝ :=
  schlafliCircle ν u / Real.pi - Real.sin (Real.pi * ν) / Real.pi * schlafliRay ν u

private theorem schlafliCircle_zero {ν : ℝ} (hν : 0 < ν) :
    schlafliCircle ν 0 = Real.sin (Real.pi * ν) / ν := by
  unfold schlafliCircle
  simp only [zero_mul, Real.exp_zero, one_mul]
  have hD (θ : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (ν * t) / ν) (Real.cos (ν * θ)) θ := by
    have h := ((Real.hasDerivAt_sin (ν * θ)).comp θ ((hasDerivAt_id θ).const_mul ν)).div_const ν
    simpa only [id_eq, Function.comp_apply, mul_one, mul_div_assoc, div_self hν.ne', mul_one] using h
  have hC : Continuous (fun θ : ℝ => Real.cos (ν * θ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ) (hC.intervalIntegrable _ _)]
  simp [mul_comm ν Real.pi]

private theorem norm_schlafliCircle_sub_zero_le (ν : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    ‖schlafliCircle ν (2 * a) - schlafliCircle ν 0‖ ≤ 4 * Real.pi * a := by
  have hCont (u : ℝ) : Continuous (fun θ : ℝ => Real.exp (u * Real.cos θ) * Real.cos (ν * θ)) := by
    fun_prop
  unfold schlafliCircle
  rw [← intervalIntegral.integral_sub ((hCont (2 * a)).intervalIntegrable _ _)
    ((hCont 0).intervalIntegrable _ _)]
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := Real.pi) (C := 4 * a)
    (f := fun θ : ℝ => Real.exp (2 * a * Real.cos θ) * Real.cos (ν * θ) -
      Real.exp (0 * Real.cos θ) * Real.cos (ν * θ)) (fun θ _ => by
      have hArg : |2 * a * Real.cos θ| ≤ 2 * a := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (by positivity : 0 ≤ 2 * a)
      have hSmall : |2 * a * Real.cos θ| ≤ 1 := hArg.trans (by linarith)
      rw [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, ← sub_one_mul, abs_mul]
      calc
        _ ≤ (2 * |2 * a * Real.cos θ|) * 1 :=
          mul_le_mul (Real.abs_exp_sub_one_le hSmall) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ _ := by linarith)
  simpa only [sub_zero, abs_of_pos Real.pi_pos, mul_assoc, mul_comm a Real.pi] using hBound

private theorem tendsto_schlafliCircle_scaled_deficit {ν : ℝ} (hν' : ν < 1) :
    Tendsto (fun a : ℝ => (schlafliCircle ν (2 * a) - schlafliCircle ν 0) / a ^ ν) (𝓝[>] 0) (𝓝 0) := by
  have hPower : Tendsto (fun a : ℝ => a ^ (1 - ν)) (𝓝[>] 0) (𝓝 0) := by
    have hC : ContinuousAt (fun a : ℝ => a ^ (1 - ν)) 0 :=
      (Real.continuous_rpow_const (sub_nonneg.mpr hν'.le)).continuousAt
    simpa only [Real.zero_rpow (sub_pos.mpr hν').ne'] using
      hC.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hPower.const_mul (4 * Real.pi))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with a (ha : 0 < a) (ha' : a < 1 / 2)
  have hScale : a / a ^ ν = a ^ (1 - ν) := by
    calc
      _ = a ^ (1 : ℝ) * a ^ (-ν) := by rw [Real.rpow_one, Real.rpow_neg ha.le, div_eq_mul_inv]
      _ = _ := by rw [← Real.rpow_add ha, sub_eq_add_neg]
  rw [norm_div, Real.norm_eq_abs (a ^ ν), abs_of_pos (Real.rpow_pos_of_pos ha _)]
  calc
    _ ≤ 4 * Real.pi * a / a ^ ν :=
      div_le_div_of_nonneg_right (norm_schlafliCircle_sub_zero_le ν ha.le ha'.le) (Real.rpow_nonneg ha.le _)
    _ = _ := by rw [mul_div_assoc, hScale]

private theorem schlafli_gamma_normalization {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    Real.sin (Real.pi * ν) / Real.pi * (Real.Gamma (1 - ν) / ν) = 1 / Real.Gamma (ν + 1) := by
  have hSin : 0 < Real.sin (Real.pi * ν) := by
    apply Real.sin_pos_of_mem_Ioo
    exact ⟨mul_pos Real.pi_pos hν, by simpa only [mul_one] using mul_lt_mul_of_pos_left hν' Real.pi_pos⟩
  have hCross := (eq_div_iff hSin.ne').1 (Real.Gamma_mul_Gamma_one_sub ν)
  apply (eq_div_iff (Real.Gamma_pos_of_pos (by positivity : 0 < ν + 1)).ne').2
  rw [Real.Gamma_add_one hν.ne']
  field_simp [hν.ne', Real.pi_ne_zero]
  linear_combination hCross

/-- Schläfli's expression has the normalized first-kind coefficient at zero for `0 < ν < 1`. -/
theorem tendsto_schlafliI_normalized {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    Tendsto (fun a : ℝ => schlafliI ν (2 * a) / a ^ ν) (𝓝[>] 0)
      (𝓝 (1 / Real.Gamma (ν + 1))) := by
  have hCircle := (tendsto_schlafliCircle_scaled_deficit hν').div_const Real.pi
  have hRay := (tendsto_schlafliRay_deficit hν hν').const_mul (Real.sin (Real.pi * ν) / Real.pi)
  have h := hCircle.add hRay
  rw [zero_div, zero_add, schlafli_gamma_normalization hν hν'] at h
  apply h.congr'
  refine Eventually.of_forall fun a => ?_
  dsimp
  rw [schlafliI, schlafliCircle_zero hν]
  ring

/-- The defining positive series has the same first-kind coefficient for every nonnegative order. -/
theorem tendsto_besselIFirst_normalized {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun a : ℝ => besselIFirst ν (2 * a) / a ^ ν) (𝓝[>] 0)
      (𝓝 (1 / Real.Gamma (ν + 1))) := by
  have hGamma : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hUp : Tendsto (fun a : ℝ => Real.exp (a ^ 2) / Real.Gamma (ν + 1)) (𝓝[>] 0)
      (𝓝 (1 / Real.Gamma (ν + 1))) := by
    have hC : ContinuousAt (fun a : ℝ => Real.exp (a ^ 2) / Real.Gamma (ν + 1)) 0 := by fun_prop
    simpa using hC.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have hPos := Real.rpow_pos_of_pos ha ν
    apply (le_div_iff₀ hPos).2
    have hSum := (summable_besselIFirst_terms hν (by positivity : 0 < 2 * a)).le_tsum 0
      (fun j _ => by positivity)
    change _ ≤ besselIFirst ν (2 * a) at hSum
    simpa [show 2 * a / 2 = a by ring, div_eq_mul_inv, mul_comm] using hSum
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have hPos := Real.rpow_pos_of_pos ha ν
    apply (div_le_iff₀ hPos).2
    have hUpper := besselIFirst_le_exp_div_gamma hν (by positivity : 0 < 2 * a)
    rw [show 2 * a / 2 = a by ring] at hUpper
    convert hUpper using 1
    ring

#print axioms tendsto_schlafliI_normalized
#print axioms tendsto_besselIFirst_normalized

end BrownianWinding

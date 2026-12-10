import BrownianWinding.G2.BesselRegularUniqueness
import BrownianWinding.G2.SchlafliIntegralDerivatives
import BrownianWinding.G2.SchlafliOrderExtension

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped Topology

private theorem tendsto_halve_right_zero : Tendsto (fun u : ℝ => u / 2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hC : ContinuousAt (fun u : ℝ => u / 2) 0 := (continuous_id.div_const _).continuousAt
    simpa only [zero_div] using hC.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact div_pos hu (by norm_num)

private theorem rescale_regular_bessel_limit {f : ℝ → ℝ} {ν c : ℝ}
    (h : Tendsto (fun a : ℝ => f (2 * a) / a ^ ν) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun u : ℝ => f u / (u / 2) ^ ν) (𝓝[>] 0) (𝓝 c) := by
  apply (h.comp tendsto_halve_right_zero).congr'
  exact Eventually.of_forall fun u => by simp only [Function.comp_apply, show 2 * (u / 2) = u by ring]

private theorem tendsto_regular_bessel_zero {f : ℝ → ℝ} {ν c : ℝ} (hν : 0 < ν)
    (h : Tendsto (fun u : ℝ => f u / (u / 2) ^ ν) (𝓝[>] 0) (𝓝 c)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hPow : Tendsto (fun u : ℝ => (u / 2) ^ ν) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => (u / 2) ^ ν) 0 :=
      ((Real.continuous_rpow_const hν.le).comp (continuous_id.div_const _)).continuousAt
    simpa only [zero_div, Real.zero_rpow hν.ne'] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hProd := h.mul hPow
  rw [mul_zero] at hProd
  apply hProd.congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity : 0 < u / 2) _).ne'

private theorem tendsto_radius_mul_besselIFirstDeriv {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun u : ℝ => u * besselIFirstDeriv ν u) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := tendsto_regular_bessel_zero hν (rescale_regular_bessel_limit (tendsto_besselIFirst_normalized hν.le))
  have h₂ := tendsto_regular_bessel_zero (show 0 < ν + 1 by positivity)
    (rescale_regular_bessel_limit (tendsto_besselIFirst_normalized (show 0 ≤ ν + 1 by positivity)))
  have hV : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (h₁.const_mul ν).add (hV.mul h₂)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  unfold besselIFirstDeriv
  field_simp [hu.ne']
  <;> ring

private theorem besselIFirst_pos {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) : 0 < besselIFirst ν u := by
  have hLower := (summable_besselIFirst_terms hν hu).le_tsum 0 (fun n _ => by positivity)
  have hx : 0 < u / 2 := by positivity
  exact (show 0 < (u / 2) ^ (2 * ((0 : ℕ) : ℝ) + ν) /
    (((0 : ℕ).factorial : ℝ) * Real.Gamma (((0 : ℕ) : ℝ) + ν + 1)) from by positivity).trans_le hLower

/-- The two regular solutions coincide for fractional orders between zero and one. -/
theorem schlafli_eq_bessel_small_order {ν u : ℝ} (hν : 0 < ν) (hν' : ν < 1) (hu : 0 < u) :
    schlafliI ν u = besselIFirst ν u := by
  have hF := rescale_regular_bessel_limit (tendsto_schlafliI_normalized hν hν')
  have hG := rescale_regular_bessel_limit (tendsto_besselIFirst_normalized hν.le)
  have hCoef : 0 < 1 / Real.Gamma (ν + 1) := one_div_pos.mpr (Real.Gamma_pos_of_pos (by positivity))
  have hRatio : Tendsto (fun u : ℝ => schlafliI ν u / besselIFirst ν u) (𝓝[>] 0) (𝓝 1) := by
    have h := hF.div hG hCoef.ne'
    rw [div_self hCoef.ne'] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have ha : 0 < (u / 2) ^ ν := Real.rpow_pos_of_pos (by positivity) _
    change (schlafliI ν u / (u / 2) ^ ν) / (besselIFirst ν u / (u / 2) ^ ν) =
      schlafliI ν u / besselIFirst ν u
    field_simp [ha.ne', (besselIFirst_pos hν.le hu).ne']
    <;> ring
  exact eq_of_modifiedBessel_regular
    (fun _ hx => hasDerivAt_schlafliI hν hx) (fun _ hx => hasDerivAt_schlafliIDeriv hν hx)
    (fun _ hx => hasDerivAt_besselIFirst_raise hν.le hx) (fun _ hx => hasDerivAt_besselIFirstDeriv hν.le hx)
    (fun _ hx => schlafliI_differentialEquation hν hx) (fun _ hx => besselIFirst_differentialEquation hν.le hx)
    (tendsto_regular_bessel_zero hν hF) (tendsto_regular_bessel_zero hν hG)
    (tendsto_radius_mul_schlafliIDeriv hν) (tendsto_radius_mul_besselIFirstDeriv hν)
    (fun _ hx => besselIFirst_pos hν.le hx) hRatio u hu

/-- Schläfli's representation of the project's actual modified Bessel series
at almost every positive real order, sufficient for its angular inversion. -/
theorem ae_schlafli_eq_besselIFirst {u : ℝ} (hu : 0 < u) :
    ∀ᵐ ν ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)), schlafliI ν u = besselIFirst ν u :=
  ae_schlafli_eq_bessel_of_base (fun hν hx => hasDerivAt_schlafliI_raise hν hx)
    (fun hν hν' hx => schlafli_eq_bessel_small_order hν hν' hx) hu

/-- The Schläfli identity with the closed-interval convention used by the
Abel-regularized Fourier transform. -/
theorem ae_besselIFirst_eq_schlafli_abelform {u : ℝ} (hu : 0 < u) :
    ∀ᵐ ν : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      besselIFirst ν u = (1 / Real.pi) *
        (∫ t in Icc (0 : ℝ) Real.pi, Real.exp (u * Real.cos t) * Real.cos (ν * t)) -
        (Real.sin (Real.pi * ν) / Real.pi) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t - ν * t)) := by
  filter_upwards [ae_schlafli_eq_besselIFirst hu] with ν hν
  rw [← hν, schlafliI, schlafliCircle, schlafliRay, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Icc_eq_integral_Ioc]
  ring

#print axioms schlafli_eq_bessel_small_order
#print axioms ae_schlafli_eq_besselIFirst
#print axioms ae_besselIFirst_eq_schlafli_abelform

end BrownianWinding

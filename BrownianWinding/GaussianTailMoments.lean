import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- A nonnegative measurable random variable with a Gaussian upper tail has
all positive real moments. -/
theorem integrable_rpow_of_gaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : AEMeasurable f μ) (hf₀ : ∀ w, 0 ≤ f w)
    {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hTail : ∀ a ≥ 0, μ {w | a ≤ f w} ≤ ENNReal.ofReal (C * Real.exp (-b * a ^ 2)))
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun w => f w ^ p) μ := by
  let g : ℝ → ℝ := fun t => p * t ^ (p - 1)
  let G : ℝ → ℝ := fun t => (C * p) * (t ^ (p - 1) * Real.exp (-b * t ^ 2))
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  have hExponent : -1 < p - 1 := by linarith
  have hIntegral (s : ℝ) : IntervalIntegrable g volume 0 s :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) hExponent).const_mul p
  have hg (s : ℝ) (hs : 0 < s) : 0 ≤ g s :=
    mul_nonneg hp.le (Real.rpow_nonneg hs.le _)
  have hgn : ∀ᵐ t ∂ν, 0 ≤ g t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hg t ht
  have hPrimitive (s : ℝ) : (∫ t in 0..s, g t) = s ^ p := by
    unfold g
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hExponent),
      sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
    field_simp
  have hLayer :=
    lintegral_comp_eq_lintegral_meas_le_mul μ (ae_of_all _ hf₀) hf
      (fun t _ => hIntegral t) hgn
  simp only [hPrimitive] at hLayer
  have hG : Integrable G ν :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hExponent).const_mul (C * p)
  have hGn : 0 ≤ᵐ[ν] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht
    exact mul_nonneg (mul_nonneg hC hp.le)
      (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)
  have hGL : (∫⁻ t, ENNReal.ofReal (G t) ∂ν) < ∞ :=
    (hasFiniteIntegral_iff_ofReal hGn).1 hG.hasFiniteIntegral
  have hCompare : (∫⁻ t, μ {w | t ≤ f w} * ENNReal.ofReal (g t) ∂ν) ≤
      ∫⁻ t, ENNReal.ofReal (G t) ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht
    have ht₀ : 0 < t := ht
    refine (mul_le_mul_of_nonneg_right (hTail t ht₀.le)
      (show 0 ≤ ENNReal.ofReal (g t) from bot_le)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le)]
    unfold g G
    congr 1
    ring
  have hPow : AEMeasurable (fun w => f w ^ p) μ :=
    (Real.continuous_rpow_const hp.le).measurable.comp_aemeasurable hf
  refine ⟨hPow.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ fun w => Real.rpow_nonneg (hf₀ w) _)]
  exact hLayer.trans_lt (hCompare.trans_lt hGL)

/-- A strongly measurable normed-space-valued random variable whose norm has
a Gaussian upper tail belongs to every positive finite Lp space. -/
theorem memLp_of_norm_gaussian_tail {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f μ)
    {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hTail : ∀ a ≥ 0, μ {w | a ≤ ‖f w‖} ≤ ENNReal.ofReal (C * Real.exp (-b * a ^ 2)))
    {p : ℝ} (hp : 0 < p) : MemLp f (ENNReal.ofReal p) μ := by
  apply (integrable_norm_rpow_iff hf (by simp [hp]) ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal hp.le]
  exact integrable_rpow_of_gaussian_tail μ (fun w => ‖f w‖)
    hf.norm.aemeasurable (fun _ => norm_nonneg _) hC hb hTail hp

#print axioms integrable_rpow_of_gaussian_tail
#print axioms memLp_of_norm_gaussian_tail

end BrownianWinding

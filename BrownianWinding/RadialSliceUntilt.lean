import BrownianWinding.LiftedWeightedLaplace
import Mathlib.Tactic.FieldSimp

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal

/-- On a radial slice where the tilt is bounded below, the fixed-frequency
integer tests recover the literal unweighted angular Fourier integral. -/
theorem integral_fixedFrequency_radialSlice_of_tiltedIntegerTests
    {μ : Measure PositiveLiftedEndpoint} {κ : Measure PositiveRadius} {w : PositiveRadius → ℝ≥0}
    (hw : Measurable w) [IsFiniteMeasure (radialTiltMeasure μ w)]
    [IsFiniteMeasure (κ.withDensity (fun r => (w r : ℝ≥0∞)))] (ξ : ℝ)
    (hTests : ∀ j : ℕ,
      (∫ z : PositiveLiftedEndpoint, (integerRadialLaplaceTest j z.1 : ℂ) *
        Complex.exp ((↑(ξ * z.2) : ℂ) * Complex.I) ∂radialTiltMeasure μ w) =
        ((∫ r, integerRadialLaplaceTest j r ∂κ.withDensity (fun r => (w r : ℝ≥0∞))) : ℝ))
    {S : Set PositiveRadius} (hS : MeasurableSet S) {a : ℝ} (ha : 0 < a)
    (hLower : ∀ r ∈ S, a ≤ (w r : ℝ)) :
    (∫ z : PositiveLiftedEndpoint in Prod.fst ⁻¹' S,
      Complex.exp ((↑(ξ * z.2) : ℂ) * Complex.I) ∂μ) = (κ.real S : ℂ) := by
  let g (r : PositiveRadius) := S.indicator (fun r => a / (w r : ℝ)) r
  let φ (z : PositiveLiftedEndpoint) := Complex.exp ((↑(ξ * z.2) : ℂ) * Complex.I)
  let T : Set PositiveLiftedEndpoint := Prod.fst ⁻¹' S
  let κw := κ.withDensity (fun r => (w r : ℝ≥0∞))
  have hT : MeasurableSet T := hS.preimage measurable_fst
  have hg : Measurable g := (measurable_const.div hw.coe_nnreal_real).indicator hS
  have hgBound (r : PositiveRadius) : |g r| ≤ 1 := by
    by_cases hr : r ∈ S
    · have hwPos : 0 < (w r : ℝ) := ha.trans_le (hLower r hr)
      rw [show g r = a / (w r : ℝ) from indicator_of_mem hr _, abs_of_nonneg (div_nonneg ha.le hwPos.le)]
      exact (div_le_one hwPos).2 (hLower r hr)
    · simp [g, hr]
  have hCancel (r : PositiveRadius) : (w r : ℝ) * g r = S.indicator (fun _ => a) r := by
    by_cases hr : r ∈ S
    · simp only [g, indicator_of_mem hr]
      exact mul_div_cancel₀ _ (ha.trans_le (hLower r hr)).ne'
    · simp [g, hr]
  have hMeasureTest := integral_fixedFrequency_eq_radial_of_integerLaplace
    (μ := radialTiltMeasure μ w) (κ := κw) ξ hTests hg hgBound
  have hPathIntegral : (∫ z, (↑(g z.1) : ℂ) * φ z ∂radialTiltMeasure μ w) =
      (a : ℂ) * ∫ z in T, φ z ∂μ := by
    unfold radialTiltMeasure
    have hWeight : Measurable (fun z : PositiveLiftedEndpoint => w z.1) := hw.comp measurable_fst
    rw [integral_withDensity_eq_integral_smul hWeight, ← integral_indicator hT, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    rw [NNReal.smul_def, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hCancel]
    by_cases hz : z.1 ∈ S
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ T from hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ T from hz)]
      simp
  have hRadialIntegral : (∫ r, g r ∂κw) = a * κ.real S := by
    unfold κw
    rw [integral_withDensity_eq_integral_smul hw]
    simp_rw [NNReal.smul_def, smul_eq_mul, hCancel]
    rw [integral_indicator_const a hS, smul_eq_mul, mul_comm]
  change (∫ z, (↑(g z.1) : ℂ) * φ z ∂radialTiltMeasure μ w) = (↑(∫ r, g r ∂κw) : ℂ) at hMeasureTest
  rw [hPathIntegral, hRadialIntegral, Complex.ofReal_mul] at hMeasureTest
  exact mul_left_cancel₀ (by exact_mod_cast ha.ne') hMeasureTest

/-- The physical radial tilt has a positive lower bound on each positive compact interval. -/
theorem exists_liftedLaplaceWeight_radial_lower (ξ : ℝ) {q a b : ℝ}
    (hq : 0 ≤ q) (ha : 0 < a) :
    ∃ c > 0, ∀ r : PositiveRadius, (r : ℝ) ∈ Icc a b → c ≤ (liftedLaplaceWeight q ξ r : ℝ) := by
  refine ⟨a ^ |ξ| * Real.exp (-q * b ^ 2), mul_pos (Real.rpow_pos_of_pos ha _) (Real.exp_pos _), ?_⟩
  intro r hr
  have hR : 0 ≤ (r : ℝ) := r.2.le
  have hSq : (r : ℝ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hR hr.2 2
  have hE : -q * b ^ 2 ≤ -q * (r : ℝ) ^ 2 := mul_le_mul_of_nonpos_left hSq (neg_nonpos.2 hq)
  rw [liftedLaplaceWeight, Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg hR _) (Real.exp_pos _).le)]
  exact mul_le_mul (Real.rpow_le_rpow ha.le hr.1 (abs_nonneg _)) (Real.exp_le_exp.2 hE)
    (Real.exp_pos _).le (Real.rpow_nonneg hR _)

#print axioms integral_fixedFrequency_radialSlice_of_tiltedIntegerTests
#print axioms exists_liftedLaplaceWeight_radial_lower

end BrownianWinding

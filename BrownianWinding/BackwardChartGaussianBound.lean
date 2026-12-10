import BrownianWinding.BackwardChartPolynomial
import BrownianWinding.BackwardChartResidual

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- Cancellation of the backward differential operator leaves a cubic/fourth
moment error. All bounds may be chosen uniformly on a localized annulus. -/
theorem norm_integral_backwardChartChange_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (v : ℝ≥0) {r T S K V D L Q : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) (hS : 0 ≤ S) (hK : 0 ≤ K) (hV : (v : ℝ) ≤ V)
    {G : ℂ → E} (hG : StronglyMeasurable G) (hBound : ∀ d, ‖G d‖ ≤ 2 * K)
    (dt dx dy dxx dxy dyy : E)
    (hDt : ‖dt‖ ≤ D) (hL : ‖dx‖ + ‖dy‖ ≤ L) (hQ : (‖dxx‖ + ‖dxy‖ + ‖dyy‖) / 2 ≤ Q)
    (hPDE : dt + (1 / 2 : ℝ) • (dxx + dyy) = 0)
    (hNear : ∀ d : ℂ, ‖d‖ ≤ r →
      ‖G d - backwardChartPolynomial (v : ℝ) dt dx dy dxx dxy dyy d‖ ≤
        T * (v : ℝ) ^ 2 + S * ‖d‖ ^ 3) :
    ‖∫ d, G d ∂gaussianIncrement v‖ ≤
      T * (v : ℝ) ^ 2 + S * ((Real.sqrt (v : ℝ)) ^ 3 * ∫ d, ‖d‖ ^ 3 ∂gaussianIncrement 1) +
        ((2 * K + V * D) * r⁻¹ ^ 4 + L * r⁻¹ ^ 3 + Q * r⁻¹ ^ 2) *
          ((Real.sqrt (v : ℝ)) ^ 4 * ∫ d, ‖d‖ ^ 4 ∂gaussianIncrement 1) := by
  haveI : IsGaussian (gaussianIncrement v) := gaussianIncrement_isGaussian v
  have hInt : Integrable G (gaussianIncrement v) :=
    (integrable_const (2 * K)).mono' hG.aestronglyMeasurable (ae_of_all _ hBound)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans hDt
  have hL₀ : 0 ≤ L := (by positivity : 0 ≤ ‖dx‖ + ‖dy‖).trans hL
  have hQ₀ : 0 ≤ Q := (by positivity : 0 ≤ (‖dxx‖ + ‖dxy‖ + ‖dyy‖) / 2).trans hQ
  have hV₀ : 0 ≤ V := v.2.trans hV
  obtain ⟨hPoly, hMean⟩ := integral_backwardChartPolynomial v dt dx dy dxx dxy dyy
  rw [hPDE, smul_zero] at hMean
  apply norm_integral_gaussian_chart_residual v hr hT hS (by positivity) hL₀ hQ₀ hInt hPoly
    hMean hNear
  intro d _
  calc
    _ ≤ ‖G d‖ + ‖backwardChartPolynomial (v : ℝ) dt dx dy dxx dxy dyy d‖ := norm_sub_le _ _
    _ ≤ 2 * K + ((v : ℝ) * ‖dt‖ + (‖dx‖ + ‖dy‖) * ‖d‖ +
        ((‖dxx‖ + ‖dxy‖ + ‖dyy‖) / 2) * ‖d‖ ^ 2) :=
      add_le_add (hBound d) (norm_backwardChartPolynomial_le v.2 dt dx dy dxx dxy dyy d)
    _ ≤ 2 * K + (V * D + L * ‖d‖ + Q * ‖d‖ ^ 2) :=
      add_le_add le_rfl (add_le_add
        (add_le_add (mul_le_mul hV hDt (norm_nonneg _) hV₀)
          (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right hQ (sq_nonneg _)))
    _ = _ := by ring

#print axioms norm_integral_backwardChartChange_le

end BrownianWinding

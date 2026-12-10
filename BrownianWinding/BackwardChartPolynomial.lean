import BrownianWinding.GaussianTaylorCoefficients
import BrownianWinding.WienerCoordinateMGF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory ProbabilityTheory
open scoped NNReal

section Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first derivative in a Cartesian direction. -/
def cartesianLinearPart (dx dy : E) (d : ℂ) : E := d.re • dx + d.im • dy

/-- The unhalved second directional derivative. The mixed coefficient
already contains both mixed entries of the Hessian. -/
def cartesianQuadraticPart (dxx dxy dyy : E) (d : ℂ) : E :=
  d.re ^ 2 • dxx + (d.re * d.im) • dxy + d.im ^ 2 • dyy

/-- The Cartesian terms and the backward time term at the same point. -/
noncomputable def backwardChartPolynomial (v : ℝ) (dt dx dy dxx dxy dyy : E) (d : ℂ) : E :=
  v • dt + cartesianLinearPart dx dy d + (1 / 2 : ℝ) • cartesianQuadraticPart dxx dxy dyy d

theorem norm_cartesianLinearPart_le (dx dy : E) (d : ℂ) :
    ‖cartesianLinearPart dx dy d‖ ≤ (‖dx‖ + ‖dy‖) * ‖d‖ := by
  unfold cartesianLinearPart
  calc
    _ ≤ ‖d.re • dx‖ + ‖d.im • dy‖ := norm_add_le _ _
    _ ≤ ‖d‖ * ‖dx‖ + ‖d‖ * ‖dy‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm d) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm d) (norm_nonneg _))
    _ = _ := by ring

theorem norm_cartesianQuadraticPart_le (dxx dxy dyy : E) (d : ℂ) :
    ‖cartesianQuadraticPart dxx dxy dyy d‖ ≤ (‖dxx‖ + ‖dxy‖ + ‖dyy‖) * ‖d‖ ^ 2 := by
  have hRe := Complex.abs_re_le_norm d
  have hIm := Complex.abs_im_le_norm d
  have hxx := pow_le_pow_left₀ (abs_nonneg d.re) hRe 2
  have hxy : |d.re| * |d.im| ≤ ‖d‖ ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hRe hIm (abs_nonneg _) (norm_nonneg _)
  have hyy := pow_le_pow_left₀ (abs_nonneg d.im) hIm 2
  unfold cartesianQuadraticPart
  calc
    _ ≤ ‖d.re ^ 2 • dxx‖ + ‖(d.re * d.im) • dxy‖ + ‖d.im ^ 2 • dyy‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖d‖ ^ 2 * ‖dxx‖ + ‖d‖ ^ 2 * ‖dxy‖ + ‖d‖ ^ 2 * ‖dyy‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_pow, abs_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hxx (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hxy (norm_nonneg _))) (mul_le_mul_of_nonneg_right hyy (norm_nonneg _))
    _ = _ := by ring

theorem norm_backwardChartPolynomial_le {v : ℝ} (hv : 0 ≤ v)
    (dt dx dy dxx dxy dyy : E) (d : ℂ) :
    ‖backwardChartPolynomial v dt dx dy dxx dxy dyy d‖ ≤
      v * ‖dt‖ + (‖dx‖ + ‖dy‖) * ‖d‖ + ((‖dxx‖ + ‖dxy‖ + ‖dyy‖) / 2) * ‖d‖ ^ 2 := by
  unfold backwardChartPolynomial
  calc
    _ ≤ ‖v • dt‖ + ‖cartesianLinearPart dx dy d‖ +
          ‖(1 / 2 : ℝ) • cartesianQuadraticPart dxx dxy dyy d‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ v * ‖dt‖ + (‖dx‖ + ‖dy‖) * ‖d‖ +
          (1 / 2 : ℝ) * ((‖dxx‖ + ‖dxy‖ + ‖dyy‖) * ‖d‖ ^ 2) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv,
        abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      exact add_le_add (add_le_add le_rfl (norm_cartesianLinearPart_le dx dy d))
        (mul_le_mul_of_nonneg_left (norm_cartesianQuadraticPart_le dxx dxy dyy d) (by norm_num))
    _ = _ := by ring

private theorem gaussianIncrement_coordinate_mean (v : ℝ≥0) (imaginary : Bool) :
    (∫ z, planarCoordinate imaginary z ∂gaussianIncrement v) = 0 := by
  have hMap := integral_map (μ := gaussianIncrement v)
    (continuous_planarCoordinate imaginary).measurable.aemeasurable
    (f := fun a : ℝ => a) measurable_id.aestronglyMeasurable
  rw [gaussianIncrement_map_planarCoordinate, integral_id_gaussianReal] at hMap
  exact hMap.symm

variable [CompleteSpace E]

/-- Centering and isotropy reduce all the Cartesian coefficients to the
backward differential operator at the right endpoint. -/
theorem integral_backwardChartPolynomial (v : ℝ≥0) (dt dx dy dxx dxy dyy : E) :
    Integrable (backwardChartPolynomial (v : ℝ) dt dx dy dxx dxy dyy) (gaussianIncrement v) ∧
      (∫ d, backwardChartPolynomial (v : ℝ) dt dx dy dxx dxy dyy d ∂gaussianIncrement v) =
        (v : ℝ) • (dt + (1 / 2 : ℝ) • (dxx + dyy)) := by
  let μ := gaussianIncrement v
  haveI : IsGaussian μ := gaussianIncrement_isGaussian v
  let R : StrongDual ℝ ℂ := Complex.reCLM
  let I : StrongDual ℝ ℂ := Complex.imCLM
  have hR := IsGaussian.memLp_dual μ R 2 (by simp)
  have hI := IsGaussian.memLp_dual μ I 2 (by simp)
  have hR₁ : Integrable (fun z : ℂ => z.re) μ := IsGaussian.integrable_dual μ R
  have hI₁ : Integrable (fun z : ℂ => z.im) μ := IsGaussian.integrable_dual μ I
  have hRR : Integrable (fun z : ℂ => z.re ^ 2) μ := hR.integrable_sq
  have hRI : Integrable (fun z : ℂ => z.re * z.im) μ := hR.integrable_mul hI
  have hII : Integrable (fun z : ℂ => z.im ^ 2) μ := hI.integrable_sq
  have hExR : (∫ z : ℂ, z.re ∂μ) = 0 := gaussianIncrement_coordinate_mean v false
  have hExI : (∫ z : ℂ, z.im ∂μ) = 0 := gaussianIncrement_coordinate_mean v true
  have hExRR : (∫ z : ℂ, z.re ^ 2 ∂μ) = (v : ℝ) := by
    simpa [R, pow_two] using integral_gaussianStep_dual_mul v R R hExR
  have hExRI : (∫ z : ℂ, z.re * z.im ∂μ) = 0 := by
    simpa [R, I] using integral_gaussianStep_dual_mul v R I hExR
  have hExII : (∫ z : ℂ, z.im ^ 2 ∂μ) = (v : ℝ) := by
    simpa [I, pow_two] using integral_gaussianStep_dual_mul v I I hExI
  have hL : Integrable (cartesianLinearPart dx dy) μ :=
    (hR₁.smul_const dx).add (hI₁.smul_const dy)
  have hQ : Integrable (cartesianQuadraticPart dxx dxy dyy) μ :=
    ((hRR.smul_const dxx).add (hRI.smul_const dxy)).add (hII.smul_const dyy)
  have hZ : Integrable (fun _ : ℂ => (v : ℝ) • dt) μ := integrable_const _
  have hHalf : Integrable (fun d => (1 / 2 : ℝ) • cartesianQuadraticPart dxx dxy dyy d) μ :=
    Integrable.fun_smul (1 / 2 : ℝ) hQ
  refine ⟨(hZ.add hL).add hHalf, ?_⟩
  have hL₀ : (∫ d, cartesianLinearPart dx dy d ∂μ) = 0 := by
    unfold cartesianLinearPart
    rw [integral_add (hR₁.smul_const dx) (hI₁.smul_const dy)]
    simp only [integral_smul_const, hExR, hExI, zero_smul, add_zero]
  have hQ₀ : (∫ d, cartesianQuadraticPart dxx dxy dyy d ∂μ) = (v : ℝ) • (dxx + dyy) := by
    unfold cartesianQuadraticPart
    have hOuter := integral_add ((hRR.smul_const dxx).add (hRI.smul_const dxy)) (hII.smul_const dyy)
    have hInner := integral_add (hRR.smul_const dxx) (hRI.smul_const dxy)
    simp only [Pi.add_apply] at hOuter hInner
    rw [hOuter, hInner]
    simp only [integral_smul_const, hExRR, hExRI, hExII, zero_smul, add_zero, smul_add]
  change (∫ d, backwardChartPolynomial (v : ℝ) dt dx dy dxx dxy dyy d ∂μ) = _
  unfold backwardChartPolynomial
  have hOuter := integral_add (hZ.add hL) hHalf
  have hInner := integral_add hZ hL
  simp only [Pi.add_apply] at hOuter hInner
  rw [hOuter, hInner, integral_const, probReal_univ,
    one_smul, hL₀, add_zero, integral_smul, hQ₀, smul_comm (1 / 2 : ℝ) (v : ℝ), ← smul_add]

#print axioms norm_backwardChartPolynomial_le
#print axioms integral_backwardChartPolynomial

end Polynomial

end BrownianWinding

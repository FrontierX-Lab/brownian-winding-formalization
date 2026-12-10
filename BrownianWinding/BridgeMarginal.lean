import BrownianWinding.EndpointIndependence
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.MeasureTheory.Integral.Prod

namespace BrownianWinding

open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal ProbabilityTheory

private theorem gaussianIncrement_integral_dual (v : ℝ≥0) (L : StrongDual ℝ ℂ) :
    (∫ z, L z ∂gaussianIncrement v) = 0 := by
  let A : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  let γ : Measure ℝ := gaussianReal 0 v
  have hmap : gaussianIncrement v = (γ.prod γ).map A := by
    unfold gaussianIncrement γ
    congr 1
    funext p
    exact (Complex.equivRealProdCLM_symm_apply p).symm
  rw [hmap, integral_map A.continuous.measurable.aemeasurable
    L.continuous.measurable.aestronglyMeasurable]
  change (∫ p, (L.comp A) p ∂γ.prod γ) = 0
  rw [integral_continuousLinearMap_prod (μ := γ) (ν := γ) IsGaussian.integrable_id
    IsGaussian.integrable_id]
  let P : ℝ →L[ℝ] ℝ := (L.comp A).comp (.inl ℝ ℝ ℝ)
  let Q : ℝ →L[ℝ] ℝ := (L.comp A).comp (.inr ℝ ℝ ℝ)
  change (∫ a, P a ∂gaussianReal 0 v) + (∫ a, Q a ∂gaussianReal 0 v) = 0
  rw [integral_continuousLinearMap_gaussianReal P, integral_continuousLinearMap_gaussianReal Q]
  simp only [map_zero, zero_add]

private theorem gaussianIncrement_variance (v : ℝ≥0) (L : StrongDual ℝ ℂ) :
    Var[L; gaussianIncrement v] = (v : ℝ) * (L 1 * L 1 + L Complex.I * L Complex.I) := by
  rw [← covariance_self L.continuous.measurable.aemeasurable, gaussianIncrement_covariance]

private theorem gaussian_eq_isotropic {ν : Measure ℂ} [IsGaussian ν] (v : ℝ≥0)
    (hMean : ∀ L : StrongDual ℝ ℂ, (∫ z, L z ∂ν) = 0)
    (hVar : ∀ L : StrongDual ℝ ℂ,
      Var[L; ν] = (v : ℝ) * (L 1 * L 1 + L Complex.I * L Complex.I)) :
    ν = gaussianIncrement v := by
  have := gaussianIncrement_isGaussian v
  apply Measure.ext_of_charFunDual
  funext L
  simp only [IsGaussian.charFunDual_eq, integral_complex_ofReal, hMean, hVar,
    gaussianIncrement_integral_dual, gaussianIncrement_variance]

/-- Scaling an isotropic planar Gaussian multiplies the coordinate variance by the square
of the scale, including for scale zero. -/
theorem gaussianIncrement_map_real_smul (v : ℝ≥0) (c : ℝ) :
    Measure.map (fun z : ℂ => c • z) (gaussianIncrement v) =
      gaussianIncrement (c ^ 2 * (v : ℝ)).toNNReal := by
  let A : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have hLA (L : StrongDual ℝ ℂ) : L ∘ A = fun z : ℂ => c * L z := by
    funext z
    change L (c • z) = c * L z
    simp only [map_smul, smul_eq_mul]
  change (gaussianIncrement v).map A = _
  have := gaussianIncrement_isGaussian v
  apply gaussian_eq_isotropic
  · intro L
    rw [integral_map A.continuous.measurable.aemeasurable L.continuous.measurable.aestronglyMeasurable]
    change (∫ z, (L ∘ A) z ∂gaussianIncrement v) = 0
    rw [hLA, integral_const_mul, gaussianIncrement_integral_dual, mul_zero]
  · intro L
    rw [variance_map L.continuous.measurable.aemeasurable A.continuous.measurable.aemeasurable,
      hLA, variance_const_mul, gaussianIncrement_variance, Real.coe_toNNReal _ (by positivity)]
    ring

/-- The continuous centered planar Brownian bridge is a Gaussian process. -/
theorem centeredBridge_isGaussianProcess {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    IsGaussianProcess (fun t : unitInterval => fun w : PlanarPath => bridgePath 1 0 0 w t) μ := by
  classical
  let E (J : Finset unitInterval) (t : unitInterval) (ht : t ∈ J) : (J → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj ⟨t, ht⟩
  apply (wiener_isGaussianProcess hμ).of_isGaussianProcess
  intro t
  let J : Finset unitInterval := {t, 1}
  refine ⟨J, E J t (by simp [J]) - (t : ℝ) • E J 1 (by simp [J]), ?_⟩
  simp [E, bridgePath]

/-- The one-time marginal of the centered unit bridge has coordinate variance t(1-t). -/
theorem centeredBridge_marginal_law {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (t : unitInterval) :
    Measure.map (fun w : PlanarPath => bridgePath 1 0 0 w t) μ =
      gaussianIncrement ((t : ℝ) * (1 - (t : ℝ))).toNNReal := by
  have := hμ.probability
  let R (w : PlanarPath) := bridgePath 1 0 0 w t
  let B (s : unitInterval) (w : PlanarPath) := w s
  have hR := (centeredBridge_isGaussianProcess hμ).hasGaussianLaw_eval t
  have := hR.isGaussian_map
  change Measure.map R μ = _
  have hW := wiener_isGaussianProcess hμ
  have hLp (L : StrongDual ℝ ℂ) (s : unitInterval) : MemLp (L ∘ B s) 2 μ :=
    ((hW.hasGaussianLaw_eval s).map L).memLp_two
  have hRL (L : StrongDual ℝ ℂ) : L ∘ R = L ∘ B t - (t : ℝ) • (L ∘ B 1) := by
    funext w
    change L ((1 - (t : ℝ)) • (0 : ℂ) + (t : ℝ) • (0 : ℂ) +
      Real.sqrt 1 • (w t - (t : ℝ) • w 1)) = L (w t) - (t : ℝ) • L (w 1)
    simp only [smul_zero, zero_add, Real.sqrt_one, one_smul, map_sub, map_smul]
  apply gaussian_eq_isotropic
  · intro L
    have hMean (s : unitInterval) : (∫ w, (L ∘ B s) w ∂μ) = 0 := by
      calc
        _ = ∫ z, L z ∂gaussianIncrement (s : ℝ).toNNReal :=
          (wiener_eval_law hμ s).integral_comp L.continuous.measurable.aestronglyMeasurable
        _ = _ := gaussianIncrement_integral_dual _ L
    rw [integral_map hR.aemeasurable L.continuous.measurable.aestronglyMeasurable]
    change (∫ w, (L ∘ R) w ∂μ) = 0
    rw [hRL]
    simp only [Pi.sub_apply]
    rw [integral_sub ((hLp L t).integrable (by norm_num))
      (((hLp L 1).const_smul _).integrable (by norm_num))]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hMean, mul_zero, sub_zero]
  · intro L
    have hV (s : unitInterval) :
        Var[L ∘ B s; μ] = (s : ℝ) * (L 1 * L 1 + L Complex.I * L Complex.I) := by
      have hlaw := wiener_eval_law hμ s
      rw [← variance_map L.continuous.measurable.aemeasurable hlaw.aemeasurable, hlaw.map_eq,
        gaussianIncrement_variance, Real.coe_toNNReal _ s.property.1]
    have hCov : cov[L ∘ B 1, L ∘ R; μ] = 0 :=
      wiener_terminal_residual_covariance_zero hμ t L L
    rw [hRL, covariance_sub_right (hLp L 1) (hLp L t) ((hLp L 1).const_smul _),
      covariance_smul_right, covariance_self (hLp L 1).aemeasurable] at hCov
    have hCovTB : cov[L ∘ B t, L ∘ B 1; μ] = (t : ℝ) * Var[L ∘ B 1; μ] := by
      rw [covariance_comm, ← sub_eq_zero]
      exact hCov
    have ht : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
    rw [variance_map L.continuous.measurable.aemeasurable hR.aemeasurable, hRL,
      variance_sub (hLp L t) ((hLp L 1).const_smul _), covariance_smul_right, hCovTB,
      variance_smul, hV t, hV 1, Real.coe_toNNReal _ ht]
    simp only [show ((1 : unitInterval) : ℝ) = 1 by rfl, one_mul]
    ring

/-- At normalized time t, the physical duration-h bridge has linear mean
and variance h * t * (1 - t) in each real coordinate. -/
theorem bridgeLaw_eval_marginal {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 ≤ h) (x z : ℂ) (t : unitInterval) :
    Measure.map (fun w : PlanarPath => w t) (bridgeLaw μ h x z) =
      Measure.map (fun u : ℂ => ((1 - (t : ℝ)) • x + (t : ℝ) • z) + u)
        (gaussianIncrement (h * (t : ℝ) * (1 - (t : ℝ))).toNNReal) := by
  let R (w : PlanarPath) := bridgePath 1 0 0 w t
  let S (u : ℂ) := Real.sqrt h • u
  let T (u : ℂ) := ((1 - (t : ℝ)) • x + (t : ℝ) • z) + u
  have hR : Measurable R := (ContinuousMap.measurable_eval t).comp (measurable_bridgePath 1 0 0)
  have hS : Measurable S := by unfold S; fun_prop
  have hT : Measurable T := by unfold T; fun_prop
  have hEq : (fun w : PlanarPath => bridgePath h x z w t) = (T ∘ S) ∘ R := by
    funext w
    simp [bridgePath, R, S, T]
  unfold bridgeLaw
  rw [Measure.map_map (ContinuousMap.measurable_eval t) (measurable_bridgePath h x z)]
  change Measure.map (fun w : PlanarPath => bridgePath h x z w t) μ = _
  rw [hEq, ← Measure.map_map (hT.comp hS) hR, ← Measure.map_map hT hS]
  have hC := centeredBridge_marginal_law hμ t
  change Measure.map T (Measure.map S (Measure.map R μ)) = Measure.map T _
  rw [show Measure.map R μ = gaussianIncrement ((t : ℝ) * (1 - (t : ℝ))).toNNReal from hC]
  rw [show Measure.map S (gaussianIncrement ((t : ℝ) * (1 - (t : ℝ))).toNNReal) =
      gaussianIncrement ((Real.sqrt h) ^ 2 * ((((t : ℝ) * (1 - (t : ℝ))).toNNReal) : ℝ)).toNNReal from
    gaussianIncrement_map_real_smul _ _]
  rw [Real.sq_sqrt hh, Real.coe_toNNReal _ (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))]
  rw [← mul_assoc]

#print axioms gaussianIncrement_map_real_smul
#print axioms centeredBridge_isGaussianProcess
#print axioms centeredBridge_marginal_law
#print axioms bridgeLaw_eval_marginal

end BrownianWinding

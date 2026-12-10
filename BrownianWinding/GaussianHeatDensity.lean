import BrownianWinding.Paths
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity

namespace BrownianWinding

open ProbabilityTheory MeasureTheory Set
open scoped NNReal ENNReal

/-- The Lebesgue density of a planar Gaussian with a common coordinate variance. -/
noncomputable def planarGaussianDensity (v : ℝ) (m y : ℂ) : ℝ :=
  Real.exp (-‖m - y‖ ^ 2 / (2 * v)) / (2 * Real.pi * v)

private theorem map_density_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (f : α → ℝ≥0∞) :
    Measure.map e (μ.withDensity f) = ν.withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    he.lintegral_map_equiv _ e]
  congr 1
  funext x
  by_cases hx : e x ∈ s
  · rw [Set.indicator_of_mem (show x ∈ e ⁻¹' s from hx), Set.indicator_of_mem hx]
    simp
  · rw [Set.indicator_of_notMem (show x ∉ e ⁻¹' s from hx), Set.indicator_of_notMem hx]

private theorem coordinate_density_product (v : ℝ≥0) (hv : v ≠ 0) (z : ℂ) :
    gaussianPDF 0 v z.re * gaussianPDF 0 v z.im =
      ENNReal.ofReal (planarGaussianDensity v 0 z) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, planarGaussianDensity, zero_sub, norm_neg]
  have hD : 0 ≤ (2 * Real.pi * (v : ℝ)) := by positivity
  have hExp : -(z.re ^ 2) / (2 * (v : ℝ)) + -(z.im ^ 2) / (2 * (v : ℝ)) =
      -‖z‖ ^ 2 / (2 * (v : ℝ)) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  calc
    _ = ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ 2 *
        (Real.exp (-(z.re ^ 2) / (2 * (v : ℝ))) *
          Real.exp (-(z.im ^ 2) / (2 * (v : ℝ)))) := by ring
    _ = _ := by
      rw [inv_pow, Real.sq_sqrt hD, ← Real.exp_add, hExp]
      calc
        _ = Real.exp (-‖z‖ ^ 2 / (2 * (v : ℝ))) * (2 * Real.pi * (v : ℝ))⁻¹ := mul_comm _ _
        _ = _ := (div_eq_mul_inv _ _).symm

/-- The centered product Gaussian used by the Wiener law equals its heat-kernel
density against planar Lebesgue area. -/
theorem gaussianIncrement_density (v : ℝ≥0) (hv : v ≠ 0) :
    gaussianIncrement v =
      (volume : Measure ℂ).withDensity (fun y => ENNReal.ofReal (planarGaussianDensity v 0 y)) := by
  let e := Complex.measurableEquivRealProd
  have hmap :
      gaussianIncrement v = Measure.map e.symm ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
    unfold gaussianIncrement
    congr 1
    funext p
    exact (Complex.equivRealProdCLM_symm_apply p).symm
  rw [hmap, gaussianReal_of_var_ne_zero 0 hv,
    prod_withDensity (measurable_gaussianPDF 0 v) (measurable_gaussianPDF 0 v)]
  change Measure.map e.symm ((volume : Measure (ℝ × ℝ)).withDensity
    (fun p => gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2)) = _
  rw [map_density_equiv e.symm Complex.volume_preserving_equiv_real_prod.symm]
  congr 1
  funext z
  exact coordinate_density_product v hv z

/-- Translating the centered Gaussian produces its density with the corresponding mean. -/
theorem translated_gaussianIncrement_density (v : ℝ≥0) (hv : v ≠ 0) (m : ℂ) :
    Measure.map (fun y : ℂ => m + y) (gaussianIncrement v) =
      (volume : Measure ℂ).withDensity (fun y => ENNReal.ofReal (planarGaussianDensity v m y)) := by
  rw [gaussianIncrement_density v hv]
  change Measure.map (MeasurableEquiv.addLeft m) _ = _
  rw [map_density_equiv _ (measurePreserving_add_left volume m)]
  congr 1
  funext z
  change ENNReal.ofReal (planarGaussianDensity v 0 ((MeasurableEquiv.addLeft m).symm z)) = _
  simp only [MeasurableEquiv.symm_addLeft, MeasurableEquiv.coe_addLeft, planarGaussianDensity,
    zero_sub, norm_neg, add_comm (-m) z, ← sub_eq_add_neg, norm_sub_rev z m]

#print axioms gaussianIncrement_density
#print axioms translated_gaussianIncrement_density

/-- Every real linear isometry of the plane preserves the nondegenerate centered Gaussian. -/
theorem gaussianIncrement_measurePreserving_linearIsometry {h : ℝ≥0} (hh : h ≠ 0)
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) : MeasurePreserving e (gaussianIncrement h) (gaussianIncrement h) := by
  let E := e.toMeasurableEquiv
  have hVolume : MeasurePreserving E (volume : Measure ℂ) volume := e.measurePreserving
  refine ⟨E.measurable, ?_⟩
  change Measure.map E (gaussianIncrement h) = gaussianIncrement h
  rw [gaussianIncrement_density h hh, map_density_equiv E hVolume]
  congr 1
  funext z
  change ENNReal.ofReal (planarGaussianDensity h 0 (e.symm z)) =
    ENNReal.ofReal (planarGaussianDensity h 0 z)
  simp only [planarGaussianDensity, zero_sub, norm_neg, e.symm.norm_map]

end BrownianWinding

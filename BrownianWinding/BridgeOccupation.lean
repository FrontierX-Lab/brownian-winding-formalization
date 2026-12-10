import BrownianWinding.BridgeDensityHeatRatio
import Mathlib.MeasureTheory.Measure.Prod

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

noncomputable def normalizedTimeMeasure : Measure unitInterval :=
  Measure.comap Subtype.val (volume : Measure ℝ)

private theorem normalizedTimeMeasure_singleton (t : unitInterval) :
    normalizedTimeMeasure {t} = 0 := by
  unfold normalizedTimeMeasure
  rw [comap_subtype_coe_apply measurableSet_Icc]
  simp

private theorem ae_normalizedTimeMeasure_interior :
    ∀ᵐ t : unitInterval ∂normalizedTimeMeasure, 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  rw [ae_iff]
  have hset : {t : unitInterval | ¬ (0 < (t : ℝ) ∧ (t : ℝ) < 1)} ⊆
      ({0} : Set unitInterval) ∪ {1} := by
    intro t ht
    have hbad : ¬ (0 < (t : ℝ) ∧ (t : ℝ) < 1) := ht
    rcases not_and_or.mp hbad with ht₀ | ht₁
    · left
      exact Set.mem_singleton_iff.mpr (Subtype.ext (le_antisymm (le_of_not_gt ht₀) t.property.1))
    · right
      exact Set.mem_singleton_iff.mpr (Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht₁)))
  exact measure_mono_null hset (measure_union_null (normalizedTimeMeasure_singleton 0)
    (normalizedTimeMeasure_singleton 1))

private theorem lintegral_pathOccupation (h : ℝ) (w : PlanarPath)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂occupationMeasure h w) =
      ENNReal.ofReal h * ∫⁻ t, f (w t) ∂normalizedTimeMeasure := by
  simp only [occupationMeasure, normalizedTimeMeasure, lintegral_smul_measure,
    lintegral_map hf w.continuous.measurable, smul_eq_mul]

/-- Actual expected occupation of a nonnegative measurable test function by the physical
pinned bridge. The normalized time integral has total mass one before multiplying by h. -/
theorem bridge_expected_occupation_heatKernel {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) (x z : ℂ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, ∫⁻ y, f y ∂occupationMeasure h w ∂bridgeLaw μ h x z) =
      ENNReal.ofReal h * ∫⁻ t : unitInterval,
        ∫⁻ y : ℂ, ENNReal.ofReal
          (heatKernel (h * (t : ℝ)) x y * heatKernel (h - h * (t : ℝ)) y z / heatKernel h x z) *
          f y ∂volume ∂normalizedTimeMeasure := by
  have := hμ.probability
  have : IsProbabilityMeasure (bridgeLaw μ h x z) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_bridgePath h x z).aemeasurable).2 inferInstance
  have : IsFiniteMeasure normalizedTimeMeasure := by
    constructor
    unfold normalizedTimeMeasure
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
    norm_num
  have hEval : Measurable (fun p : PlanarPath × unitInterval => p.1 p.2) := by
    exact (show Continuous (fun p : PlanarPath × unitInterval => p.1 p.2) by fun_prop).measurable
  simp_rw [lintegral_pathOccupation h _ hf]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (μ := bridgeLaw μ h x z) (ν := normalizedTimeMeasure)
      (f := fun w t => f (w t)) (hf.comp hEval).aemeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_normalizedTimeMeasure_interior] with t ht
  rw [← lintegral_map hf (ContinuousMap.measurable_eval t),
    bridgeLaw_eval_transitionDensity hμ hh x z t ht.1 ht.2]
  apply lintegral_withDensity_eq_lintegral_mul volume _ hf
  unfold heatKernel
  fun_prop

#print axioms bridge_expected_occupation_heatKernel

end BrownianWinding

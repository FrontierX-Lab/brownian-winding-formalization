import BrownianWinding.BridgeOccupationCoefficient

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

private theorem normalizedTimeMeasure_univ : normalizedTimeMeasure univ = 1 := by
  unfold normalizedTimeMeasure
  rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

/-- Outside the confinement set, the normalized bridge coefficient has mass at most
the bridge duration times the probability of leaving that set. -/
theorem bridgeCoefficient_lintegral_outside_confinement_le {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h : ℝ} (hh : 0 < h) (x z : ℂ)
    {D : Set ℂ} (hD : MeasurableSet D) :
    (∫⁻ y in Dᶜ, ENNReal.ofReal (2 * Real.pi * bridgeCoefficient h x z y) ∂volume) ≤
      ENNReal.ofReal h * (bridgeLaw μ h x z) ({w | ∀ t, w t ∈ D}ᶜ) := by
  classical
  let E : Set PlanarPath := {w | ∀ t, w t ∈ D}ᶜ
  let f : ℂ → ℝ≥0∞ := Dᶜ.indicator (fun _ => 1)
  let c : ℂ → ℝ≥0∞ := fun y => ENNReal.ofReal (2 * Real.pi * bridgeCoefficient h x z y)
  let P : Measure PlanarPath := bridgeLaw μ h x z
  have hf : Measurable f := measurable_const.indicator hD.compl
  have hOcc (w : PlanarPath) : (∫⁻ y, f y ∂occupationMeasure h w) =
      ENNReal.ofReal h * ∫⁻ t, f (w t) ∂normalizedTimeMeasure := by
    simp only [occupationMeasure, normalizedTimeMeasure, lintegral_smul_measure,
      lintegral_map hf w.continuous.measurable, smul_eq_mul]
  have hBound (w : PlanarPath) : (∫⁻ y, f y ∂occupationMeasure h w) ≤
      E.indicator (fun _ => ENNReal.ofReal h) w := by
    rw [hOcc]
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have hLe : (∫⁻ t, f (w t) ∂normalizedTimeMeasure) ≤ 1 := by
        calc
          _ ≤ ∫⁻ _ : unitInterval, (1 : ℝ≥0∞) ∂normalizedTimeMeasure := by
            apply lintegral_mono
            intro t
            exact Set.indicator_le_self' (fun _ _ => zero_le) _
          _ = 1 := by simp only [lintegral_one, normalizedTimeMeasure_univ]
      exact mul_le_of_le_one_right' hLe
    · rw [Set.indicator_of_notMem hw]
      have hwD : ∀ t, w t ∈ D := by simpa [E] using hw
      have hZero (t : unitInterval) : f (w t) = 0 := by
        have ht : w t ∉ Dᶜ := by simpa only [Set.mem_compl_iff, not_not] using hwD t
        exact Set.indicator_of_notMem ht _
      simp only [hZero, lintegral_zero, mul_zero, le_refl]
  have hDensity : (∫⁻ y in Dᶜ, c y ∂volume) = ∫⁻ y, c y * f y ∂volume := by
    rw [← lintegral_indicator hD.compl]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Dᶜ <;> simp [f, hy]
  change (∫⁻ y in Dᶜ, c y ∂volume) ≤ ENNReal.ofReal h * P E
  rw [hDensity, ← bridge_expected_occupation_coefficient hμ hh x z hf]
  calc
    _ ≤ ∫⁻ w, E.indicator (fun _ => ENNReal.ofReal h) w ∂P := lintegral_mono hBound
    _ ≤ _ := lintegral_indicator_const_le E _

/-- The single-bridge bound in §6.6, in the paper's real normalization. -/
theorem bridgeCoefficient_integral_outside_confinement_le {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h : ℝ} (hh : 0 < h) (x z : ℂ)
    {D : Set ℂ} (hD : MeasurableSet D) :
    (∫ y in Dᶜ, bridgeCoefficient h x z y ∂volume) ≤
      h * (bridgeLaw μ h x z).real ({w | ∀ t, w t ∈ D}ᶜ) / (2 * Real.pi) := by
  let E : Set PlanarPath := {w | ∀ t, w t ∈ D}ᶜ
  let P : Measure PlanarPath := bridgeLaw μ h x z
  have := hμ.probability
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_bridgePath h x z).aemeasurable).2 inferInstance
  have hci : Integrable (bridgeCoefficient h x z) := by
    by_contra hn
    have hval := integral_bridgeCoefficient hh x z
    rw [integral_undef hn] at hval
    exact (show 0 < h / (2 * Real.pi) from by positivity).ne' hval.symm
  have hscaled : Integrable (fun y : ℂ => 2 * Real.pi * bridgeCoefficient h x z y)
      ((volume : Measure ℂ).restrict Dᶜ) := hci.integrableOn.const_mul _
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℂ).restrict Dᶜ]
      fun y => 2 * Real.pi * bridgeCoefficient h x z y :=
    ae_of_all _ fun y => mul_nonneg (by positivity) (bridgeCoefficient_nonneg h x z y)
  have hLe := bridgeCoefficient_lintegral_outside_confinement_le hμ hh x z hD
  have hFinite : ENNReal.ofReal h * P E ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P E)
  have hReal := ENNReal.toReal_mono hFinite hLe
  rw [← integral_eq_lintegral_of_nonneg_ae hNonneg hscaled.aestronglyMeasurable,
    integral_const_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le] at hReal
  apply (le_div_iff₀ (show 0 < 2 * Real.pi by positivity)).2
  simpa only [Measure.real, mul_comm] using hReal

theorem bridgeCoefficient_integral_outside_ball_le {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h : ℝ} (hh : 0 < h) (x z center : ℂ) (r : ℝ) :
    (∫ y in (Metric.ball center r)ᶜ, bridgeCoefficient h x z y ∂volume) ≤
      h * (bridgeLaw μ h x z).real ({w | ∀ t, w t ∈ Metric.ball center r}ᶜ) / (2 * Real.pi) :=
  bridgeCoefficient_integral_outside_confinement_le hμ hh x z Metric.isOpen_ball.measurableSet

/-- Summing the single-bridge estimate when the exit probability is bounded uniformly. -/
theorem sum_bridgeCoefficient_integral_outside_confinement_le {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {ι : Type*} (I : Finset ι) (h : ι → ℝ)
    (x z : ι → ℂ) (D : ι → Set ℂ) (η : ℝ)
    (hh : ∀ i ∈ I, 0 < h i) (hD : ∀ i ∈ I, MeasurableSet (D i))
    (hExit : ∀ i ∈ I,
      (bridgeLaw μ (h i) (x i) (z i)).real ({w | ∀ t, w t ∈ D i}ᶜ) ≤ η) :
    (∑ i ∈ I, ∫ y in (D i)ᶜ, bridgeCoefficient (h i) (x i) (z i) y ∂volume) ≤
      (∑ i ∈ I, h i) * η / (2 * Real.pi) := by
  calc
    _ ≤ ∑ i ∈ I, h i * η / (2 * Real.pi) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (bridgeCoefficient_integral_outside_confinement_le hμ (hh i hi) (x i) (z i)
        (hD i hi)).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hExit i hi) (hh i hi).le)
            (by positivity))
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

#print axioms bridgeCoefficient_lintegral_outside_confinement_le
#print axioms bridgeCoefficient_integral_outside_confinement_le
#print axioms bridgeCoefficient_integral_outside_ball_le
#print axioms sum_bridgeCoefficient_integral_outside_confinement_le

end BrownianWinding

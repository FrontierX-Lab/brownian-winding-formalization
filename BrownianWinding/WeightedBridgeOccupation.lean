import BrownianWinding.MeshCore
import BrownianWinding.OccupationMeasureFacts

namespace BrownianWinding

open scoped BoundedContinuousFunction

open MeasureTheory Set
open scoped ENNReal NNReal

/-- On a confined path the spatial test differs from its center value
by the Lipschitz constant times the confinement radius and the duration. -/
theorem occupation_integral_close_of_staysIn {h r : ℝ} (hh : 0 ≤ h) {x : ℂ}
    {w : PlanarPath} (hw : w ∈ staysIn (Metric.ball x r)) (f : ℂ →ᵇ ℝ) {J : ℝ≥0}
    (hJ : LipschitzWith J f) :
    |(∫ y, f y ∂occupationMeasure h w) - h * f x| ≤ h * (J * r) := by
  letI : IsProbabilityMeasure normalizedTimeMeasure := ⟨normalizedTimeMeasure_mass⟩
  have hInt : Integrable (fun t : unitInterval => f (w t)) normalizedTimeMeasure :=
    (f.compContinuous w).integrable (μ := normalizedTimeMeasure)
  rw [occupation_integral_time, ENNReal.toReal_ofReal hh, ← mul_sub, abs_mul, abs_of_nonneg hh]
  apply mul_le_mul_of_nonneg_left _ hh
  have he : ∫ _ : unitInterval, f x ∂normalizedTimeMeasure = f x := by simp
  rw [← he, ← integral_sub hInt (integrable_const _)]
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun t => by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hJ.dist_le_mul (w t) x).trans (mul_le_mul_of_nonneg_left (hw t).le J.2))).trans_eq (by simp)

/-- Under the actual, unconditioned bridge law, the expected occupation test
has an additional error of at most twice its sup norm times exit probability. -/
theorem bridge_occupation_integral_mean_close {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) (x z : ℂ) (f : ℂ →ᵇ ℝ) {J : ℝ≥0} (hJ : LipschitzWith J f) :
    let P := bridgeLaw μ h x z
    |(∫ w, (∫ y, f y ∂occupationMeasure h w) ∂P) - h * f x| ≤
      h * (J * r + 2 * ‖f‖ * P.real (staysIn (Metric.ball x r))ᶜ) := by
  letI := hμ.probability
  let P := bridgeLaw μ h x z
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath h x z).aemeasurable).2 inferInstance
  let G (w : PlanarPath) := ∫ y, f y ∂occupationMeasure h w
  let E := staysIn (Metric.ball x r)
  have hE : MeasurableSet E := measurableSet_staysIn_ball x r
  let B (w : PlanarPath) := h * (J * r) + Eᶜ.indicator (fun _ => h * (2 * ‖f‖)) w
  have hG : Integrable G P := by
    refine (integrable_const (h * ‖f‖)).mono' (measurable_occupation_integral h f).aestronglyMeasurable ?_
    refine ae_of_all _ fun w => ?_
    simpa only [G, Real.norm_eq_abs, ENNReal.toReal_ofReal hh] using occupation_integral_abs_le h w f
  have hB : Integrable B P := (integrable_const _).add ((integrable_const _).indicator hE.compl)
  have hPoint (w : PlanarPath) : |G w - h * f x| ≤ B w := by
    by_cases hw : w ∈ E
    · dsimp only [B]
      rw [indicator_of_notMem (by simpa only [mem_compl_iff, not_not] using hw), add_zero]
      exact occupation_integral_close_of_staysIn hh hw f hJ
    · dsimp only [B]
      rw [indicator_of_mem hw]
      have hG₀ : |G w| ≤ h * ‖f‖ := by
        simpa only [G, ENNReal.toReal_ofReal hh] using occupation_integral_abs_le h w f
      have hF : |f x| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x
      have hJR : 0 ≤ h * ((J : ℝ) * r) := by positivity
      calc
        _ ≤ |G w| + h * |f x| := by
          simpa only [abs_mul, abs_of_nonneg hh] using abs_sub (G w) (h * f x)
        _ ≤ h * ‖f‖ + h * ‖f‖ := add_le_add hG₀ (mul_le_mul_of_nonneg_left hF hh)
        _ ≤ _ := by linarith only [hJR]
  have hCenter : ∫ _ : PlanarPath, h * f x ∂P = h * f x := by simp
  change |(∫ w, G w ∂P) - h * f x| ≤ _
  rw [← hCenter, ← integral_sub hG (integrable_const _)]
  calc
    _ ≤ ∫ w, |G w - h * f x| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ w, B w ∂P := integral_mono_ae (hG.sub (integrable_const _)).abs hB (ae_of_all _ hPoint)
    _ = _ := by
      unfold B
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hE.compl),
        integral_indicator hE.compl, setIntegral_const, integral_const, probReal_univ,
        one_smul, smul_eq_mul]
      ring

#print axioms bridge_occupation_integral_mean_close

end BrownianWinding

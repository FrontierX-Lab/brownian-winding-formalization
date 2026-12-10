import BrownianWinding.BridgeOccupationCoefficient
import BrownianWinding.OccupationMeasureFacts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace BrownianWinding

open scoped BoundedContinuousFunction

open MeasureTheory Filter Set
open scoped ENNReal

/-- The physical short-bridge occupation identity for a bounded continuous
real test, including tests which change sign. -/
theorem bridge_expected_occupation_coefficient_real {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h : ℝ} (hh : 0 < h) (x z : ℂ) (f : ℂ →ᵇ ℝ) :
    (∫ w, (∫ y, f y ∂occupationMeasure h w) ∂bridgeLaw μ h x z) =
      2 * Real.pi * ∫ y : ℂ, f y * bridgeCoefficient h x z y := by
  letI := hμ.probability
  let P := bridgeLaw μ h x z
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath h x z).aemeasurable).2 inferInstance
  let d (y : ℂ) := 2 * Real.pi * bridgeCoefficient h x z y
  have hd₀ (y : ℂ) : 0 ≤ d y := mul_nonneg (by positivity) (bridgeCoefficient_nonneg h x z y)
  have hu : Measurable (fun y : ℂ => bridgeU h x z y) := by unfold bridgeU; fun_prop
  have hφ : Measurable (fun y : ℂ => bridgePhi x z y) := by
    unfold bridgePhi
    exact Complex.measurable_arg.comp (by fun_prop)
  have hK : Measurable besselKZero := by
    have hJoint : Measurable (fun q : ℝ × ℝ => Real.exp (-q.1 * Real.cosh q.2)) := by fun_prop
    exact (hJoint.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have hd : Measurable d := by
    dsimp only [d, bridgeCoefficient]
    exact measurable_const.mul
      ((((hu.neg.mul (Real.continuous_cos.measurable.comp hφ)).exp).mul (hK.comp hu)).div_const _)
  let ρ : Measure ℂ := volume.withDensity (fun y => ENNReal.ofReal (d y))
  have hm (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ w, ∫⁻ y, g y ∂occupationMeasure h w ∂P) = ∫⁻ y, g y ∂ρ := by
    rw [bridge_expected_occupation_coefficient hμ hh x z hg]
    exact (lintegral_withDensity_eq_lintegral_mul volume (ENNReal.measurable_ofReal.comp hd) hg).symm
  have hρMass : ρ univ = ENNReal.ofReal h := by
    have hOne := (hm 1 measurable_const).symm
    simpa only [Pi.one_apply, lintegral_const, occupationMeasure_mass, measure_univ,
      one_mul, mul_one] using hOne
  haveI : IsFiniteMeasure ρ := ⟨hρMass ▸ ENNReal.ofReal_lt_top⟩
  have hG (g : ℂ →ᵇ ℝ) : Integrable (fun w => ∫ y, g y ∂occupationMeasure h w) P :=
    (integrable_const (h * ‖g‖)).mono' (measurable_occupation_integral h g).aestronglyMeasurable
      (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hh.le] using
        occupation_integral_abs_le h w g)
  have hPos (g : ℂ →ᵇ ℝ) (hg₀ : ∀ y, 0 ≤ g y) :
      (∫ w, (∫ y, g y ∂occupationMeasure h w) ∂P) = ∫ y, g y ∂ρ := by
    have hOne (w : PlanarPath) : ENNReal.ofReal (∫ y, g y ∂occupationMeasure h w) =
        ∫⁻ y, ENNReal.ofReal (g y) ∂occupationMeasure h w := by
      haveI : IsFiniteMeasure (occupationMeasure h w) := ⟨occupationMeasure_mass h w ▸ ENNReal.ofReal_lt_top⟩
      exact ofReal_integral_eq_lintegral_ofReal
        (g.integrable (μ := occupationMeasure h w)) (ae_of_all _ hg₀)
    have hPNonneg : 0 ≤ᵐ[P] fun w => ∫ y, g y ∂occupationMeasure h w :=
      ae_of_all _ fun _ => integral_nonneg hg₀
    have hLhs := ofReal_integral_eq_lintegral_ofReal (hG g) hPNonneg
    have hRhs := ofReal_integral_eq_lintegral_ofReal (g.integrable (μ := ρ)) (ae_of_all _ hg₀)
    refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => integral_nonneg hg₀))
      (integral_nonneg hg₀)).mp ?_
    rw [hLhs, hRhs]
    simp_rw [hOne]
    exact hm _ (ENNReal.measurable_ofReal.comp g.continuous.measurable)
  have hSigned : (∫ w, (∫ y, f y ∂occupationMeasure h w) ∂P) = ∫ y, f y ∂ρ := by
    let fPos : ℂ →ᵇ ℝ := f ⊔ 0
    let fNeg : ℂ →ᵇ ℝ := -f ⊔ 0
    have hF (y : ℂ) : f y = fPos y - fNeg y := by
      change f y = max (f y) 0 - max (-f y) 0
      by_cases H : 0 ≤ f y
      · rw [max_eq_left H, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
    have hFInt (w : PlanarPath) : (∫ y, f y ∂occupationMeasure h w) =
        (∫ y, fPos y ∂occupationMeasure h w) - ∫ y, fNeg y ∂occupationMeasure h w := by
      haveI : IsFiniteMeasure (occupationMeasure h w) := ⟨occupationMeasure_mass h w ▸ ENNReal.ofReal_lt_top⟩
      rw [← integral_sub (fPos.integrable (μ := occupationMeasure h w))
        (fNeg.integrable (μ := occupationMeasure h w))]
      exact integral_congr_ae (ae_of_all _ hF)
    have hFPos (y : ℂ) : 0 ≤ fPos y := le_max_right _ _
    have hFNeg (y : ℂ) : 0 ≤ fNeg y := le_max_right _ _
    simp_rw [hFInt]
    rw [integral_sub (hG fPos) (hG fNeg), hPos fPos hFPos, hPos fNeg hFNeg,
      ← integral_sub (fPos.integrable (μ := ρ)) (fNeg.integrable (μ := ρ))]
    exact integral_congr_ae (ae_of_all _ fun y => (hF y).symm)
  change (∫ w, (∫ y, f y ∂occupationMeasure h w) ∂P) = _
  rw [hSigned]
  change (∫ y, f y ∂(volume : Measure ℂ).withDensity (ENNReal.ofReal ∘ d)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure ℂ))
    (ENNReal.measurable_ofReal.comp hd) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (ENNReal.ofReal (d y)).toReal • f y = 2 * Real.pi * (f y * bridgeCoefficient h x z y)
  rw [ENNReal.toReal_ofReal (hd₀ y), smul_eq_mul]
  unfold d
  ring

#print axioms bridge_expected_occupation_coefficient_real

end BrownianWinding

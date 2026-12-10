import BrownianWinding.Paths
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic.Abel

namespace BrownianWinding

open ProbabilityTheory MeasureTheory Set
open scoped ENNReal NNReal

/-- The actual terminal point of unit-time motion has the prescribed planar Gaussian law. -/
theorem wiener_terminal_law {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    Measure.map (fun w : PlanarPath => w 1) μ = gaussianIncrement 1 := by
  calc
    _ = Measure.map (fun w : PlanarPath => w 1 - w 0) μ := by
      apply Measure.map_congr
      filter_upwards [hμ.startsAtZero] with w hw
      simp [hw]
    _ = _ := by
      have hb := hμ.gaussianIncrements (0 : unitInterval) (1 : unitInterval) (by simp)
      have ht : (⟨((1 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ), by simp⟩ : ℝ≥0) = 1 := by
        apply NNReal.eq
        change ((1 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ) = ((1 : ℝ≥0) : ℝ)
        rw [NNReal.coe_one]
        simp
      rw [ht] at hb
      exact hb

/-- The nonsingular planar Gaussian used at time one has no mass at the origin. -/
theorem gaussianIncrement_one_origin_zero :
    gaussianIncrement 1 ({0} : Set ℂ) = 0 := by
  let f : ℝ × ℝ → ℂ := fun xy => (xy.1 : ℂ) + (xy.2 : ℂ) * Complex.I
  let γ : Measure ℝ := gaussianReal 0 1
  have hf : Measurable f := by unfold f; fun_prop
  change Measure.map f (γ.prod γ) {0} = 0
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  have hsub : f ⁻¹' ({0} : Set ℂ) ⊆ ({0} : Set ℝ) ×ˢ univ := by
    intro xy hxy
    have hxy0 : f xy = 0 := hxy
    have hx : xy.1 = 0 := by
      simpa [f, Complex.add_re, Complex.mul_re] using congrArg Complex.re hxy0
    exact ⟨hx, mem_univ _⟩
  apply le_antisymm ((measure_mono hsub).trans ?_) (by positivity)
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal (by norm_num)
  simp [Measure.prod_prod]

/-- The endpoint can be assumed nonzero in the conditional mean argument. -/
theorem ae_wiener_terminal_ne_zero {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    ∀ᵐ w ∂μ, w 1 ≠ 0 := by
  have hMeas : Measurable (fun w : PlanarPath => w 1) :=
    ContinuousMap.measurable_eval _
  have h := wiener_terminal_law hμ
  have hd := congrArg (fun P : Measure ℂ => P ({0} : Set ℂ)) h
  rw [Measure.map_apply hMeas (measurableSet_singleton _), gaussianIncrement_one_origin_zero] at hd
  have hpre : (fun w : PlanarPath => w 1) ⁻¹' ({0} : Set ℂ) = {w | w 1 = 0} := by
    ext w
    simp
  rw [hpre] at hd
  rw [ae_iff]
  simpa only [not_ne_iff] using hd

/-- The unit-time path is reconstructed exactly by pinning to its own terminal point. -/
theorem bridgePath_at_own_terminal (w : PlanarPath) : bridgePath 1 0 (w 1) w = w := by
  ext t
  change (1 - (t : ℝ)) • (0 : ℂ) + (t : ℝ) • w 1 +
      Real.sqrt 1 • (w t - (t : ℝ) • w 1) = w t
  simp only [smul_zero, zero_add, Real.sqrt_one, one_smul]
  abel

/-- Reattach a terminal point to the centered bridge without changing its residual path. -/
noncomputable def reattachTerminal (p : ℂ × PlanarPath) : PlanarPath :=
  ⟨fun t => (t : ℝ) • p.1 + p.2 t, by fun_prop⟩

theorem measurable_reattachTerminal : Measurable reattachTerminal := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_fst.const_smul (t : ℝ)).add
    ((ContinuousMap.measurable_eval t).comp measurable_snd)

theorem measurable_pinnedResidual : Measurable (bridgePath 1 0 0) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun w : PlanarPath =>
    (1 - (t : ℝ)) • (0 : ℂ) + (t : ℝ) • (0 : ℂ) +
      Real.sqrt 1 • (w t - (t : ℝ) • w 1))
  fun_prop

theorem reattachTerminal_apply_pinnedResidual (z : ℂ) (w : PlanarPath) :
    reattachTerminal (z, bridgePath 1 0 0 w) = bridgePath 1 0 z w := by
  ext t
  change (t : ℝ) • z + ((1 - (t : ℝ)) • (0 : ℂ) + (t : ℝ) • (0 : ℂ) +
      Real.sqrt 1 • (w t - (t : ℝ) • w 1)) =
    (1 - (t : ℝ)) • (0 : ℂ) + (t : ℝ) • z + Real.sqrt 1 • (w t - (t : ℝ) • w 1)
  simp only [smul_zero, zero_add, add_zero]

/-- Derive the conditional integral formula from the Gaussian independence of the
actual terminal value and the centered residual path. -/
theorem integral_wiener_eq_terminal_bridge_integral {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ)
    (hInd : IndepFun (fun w : PlanarPath => w 1) (bridgePath 1 0 0) μ)
    (F : PlanarPath → ℝ) (hF : Measurable F) (hInt : Integrable F μ) :
    (∫ w, F w ∂μ) =
      ∫ z, (∫ v, F v ∂bridgeLaw μ 1 0 z) ∂gaussianIncrement 1 := by
  have := hμ.probability
  let endpt : PlanarPath → ℂ := fun w => w 1
  let residual : PlanarPath → PlanarPath := bridgePath 1 0 0
  let ν : Measure ℂ := gaussianIncrement 1
  let ρ : Measure PlanarPath := Measure.map residual μ
  have he : Measurable endpt := ContinuousMap.measurable_eval _
  have hr : Measurable residual := measurable_pinnedResidual
  have : IsProbabilityMeasure ν := by
    rw [show ν = Measure.map endpt μ from (wiener_terminal_law hμ).symm]
    exact (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2
    inferInstance
  have hjoint : Measure.map (fun w => (endpt w, residual w)) μ = ν.prod ρ := by
    simpa only [endpt, residual, ν, ρ, wiener_terminal_law hμ] using
      hInd.map_prod_eq_prod_map_map he.aemeasurable hr.aemeasurable
  have hPush : Measure.map reattachTerminal (ν.prod ρ) = μ := by
    rw [← hjoint, Measure.map_map measurable_reattachTerminal (he.prodMk hr)]
    have hid : reattachTerminal ∘ (fun w => (endpt w, residual w)) = id := by
      funext w
      simp only [Function.comp_apply, endpt, residual, id_eq, reattachTerminal_apply_pinnedResidual,
        bridgePath_at_own_terminal]
    rw [hid, Measure.map_id]
  have hInt' : Integrable (F ∘ reattachTerminal) (ν.prod ρ) :=
    (integrable_map_measure hF.aestronglyMeasurable measurable_reattachTerminal.aemeasurable).mp
      (hPush.symm ▸ hInt)
  have hzMap (z : ℂ) : Measure.map (fun v => reattachTerminal (z, v)) ρ =
      bridgeLaw μ 1 0 z := by
    have hm : Measurable (fun v : PlanarPath => reattachTerminal (z, v)) :=
      measurable_reattachTerminal.comp (measurable_const.prodMk measurable_id)
    unfold bridgeLaw ρ
    rw [Measure.map_map hm hr]
    congr 1
    funext w
    exact reattachTerminal_apply_pinnedResidual z w
  change (∫ w, F w ∂μ) = ∫ z, (∫ v, F v ∂bridgeLaw μ 1 0 z) ∂ν
  calc
    _ = ∫ p, F (reattachTerminal p) ∂ν.prod ρ := by
      rw [← integral_map measurable_reattachTerminal.aemeasurable hF.aestronglyMeasurable, hPush]
    _ = ∫ z, (∫ v, F (reattachTerminal (z, v)) ∂ρ) ∂ν := integral_prod _ hInt'
    _ = _ := integral_congr_ae (.of_forall fun z => by
      have hm : Measurable (fun v : PlanarPath => reattachTerminal (z, v)) :=
        measurable_reattachTerminal.comp (measurable_const.prodMk measurable_id)
      change (∫ v, F (reattachTerminal (z, v)) ∂ρ) =
        ∫ v, F v ∂bridgeLaw μ 1 0 z
      rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable, hzMap z])

#print axioms wiener_terminal_law
#print axioms ae_wiener_terminal_ne_zero
#print axioms bridgePath_at_own_terminal
#print axioms integral_wiener_eq_terminal_bridge_integral

end BrownianWinding

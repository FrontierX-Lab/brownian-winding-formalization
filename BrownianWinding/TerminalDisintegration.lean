import BrownianWinding.EndpointLaw
import BrownianWinding.EndpointIndependence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel

namespace BrownianWinding

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Terminal disintegration of the actual motion of duration h and initial
point x, allowing the observable to depend explicitly on the endpoint. -/
theorem lintegral_motion_terminal_joint {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (h : ℝ) (x : ℂ) {F : ℂ × PlanarPath → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ w, F (x + Real.sqrt h • w 1, ⟨fun t => x + motionPath h w t, by fun_prop⟩) ∂μ) =
      ∫⁻ z, (∫⁻ v, F (z, v) ∂bridgeLaw μ h x z)
        ∂Measure.map (fun z : ℂ => x + Real.sqrt h • z) (gaussianIncrement 1) := by
  haveI := hμ.probability
  let e (z : ℂ) : ℂ := x + Real.sqrt h • z
  let p (w : PlanarPath) : PlanarPath := bridgePath 1 0 0 w
  let ν : Measure ℂ := gaussianIncrement 1
  let ρ : Measure PlanarPath := Measure.map p μ
  let A (b : ℂ × PlanarPath) : PlanarPath :=
    ⟨fun t => (1 - (t : ℝ)) • x + (t : ℝ) • e b.1 + Real.sqrt h • b.2 t, by fun_prop⟩
  let f (b : ℂ × PlanarPath) : ℝ≥0∞ := F (e b.1, A b)
  have he : Measurable e := measurable_const.add (measurable_id.const_smul (Real.sqrt h))
  have hp : Measurable p := measurable_pinnedResidual
  have hEnd : Measurable (fun w : PlanarPath => w 1) := ContinuousMap.measurable_eval 1
  have hA : Measurable A := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun b : ℂ × PlanarPath =>
      (1 - (t : ℝ)) • x + (t : ℝ) • e b.1 + Real.sqrt h • b.2 t)
    have hz : Measurable (fun b : ℂ × PlanarPath => e b.1) := he.comp measurable_fst
    have hb : Measurable (fun b : ℂ × PlanarPath => b.2 t) :=
      (ContinuousMap.measurable_eval t).comp measurable_snd
    fun_prop
  have hf : Measurable f := hF.comp ((he.comp measurable_fst).prodMk hA)
  haveI : IsProbabilityMeasure ν := by
    rw [show ν = Measure.map (fun w : PlanarPath => w 1) μ from (wiener_terminal_law hμ).symm]
    exact (Measure.isProbabilityMeasure_map_iff hEnd.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have hJoint : Measure.map (fun w : PlanarPath => (w 1, p w)) μ = ν.prod ρ := by
    simpa only [p, ν, ρ, wiener_terminal_law hμ] using
      (wiener_terminal_indep_pinnedResidual hμ).map_prod_eq_prod_map_map
        hEnd.aemeasurable hp.aemeasurable
  have hAp (z : ℂ) (w : PlanarPath) : A (z, p w) = bridgePath h x (e z) w := by
    ext t
    change (1 - (t : ℝ)) • x + (t : ℝ) • e z + Real.sqrt h • (bridgePath 1 0 0 w) t = _
    simp [bridgePath]
  have hMotion (w : PlanarPath) :
      A (w 1, p w) = ⟨fun t => x + motionPath h w t, by fun_prop⟩ := by
    rw [hAp]
    ext t
    change (1 - (t : ℝ)) • x + (t : ℝ) • (x + Real.sqrt h • w 1) +
      Real.sqrt h • (w t - (t : ℝ) • w 1) = x + Real.sqrt h • w t
    simp only [sub_smul, one_smul, smul_sub, smul_add, smul_smul, mul_comm]
    abel
  have hFib (z : ℂ) : (∫⁻ v, f (z, v) ∂ρ) =
      ∫⁻ v, F (e z, v) ∂bridgeLaw μ h x (e z) := by
    have h₁ : Measurable (fun v : PlanarPath => f (z, v)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have h₂ : Measurable (fun v : PlanarPath => F (e z, v)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [show ρ = Measure.map p μ from rfl, lintegral_map h₁ hp,
      bridgeLaw, lintegral_map h₂ (measurable_bridgePath h x (e z))]
    exact lintegral_congr fun w => by
      change F (e z, A (z, p w)) = _
      rw [hAp]
  have hOuter : Measurable (fun z => ∫⁻ v, F (z, v) ∂bridgeLaw μ h x z) := by
    have hB : Measurable (fun b : ℂ × PlanarPath => bridgePath h x b.1 b.2) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      change Measurable (fun b : ℂ × PlanarPath =>
        (1 - (t : ℝ)) • x + (t : ℝ) • b.1 + Real.sqrt h • (b.2 t - (t : ℝ) • b.2 1))
      have hEval (s : unitInterval) : Measurable (fun b : ℂ × PlanarPath => b.2 s) :=
        (ContinuousMap.measurable_eval s).comp measurable_snd
      fun_prop
    have hG : Measurable (fun b : ℂ × PlanarPath => F (b.1, bridgePath h x b.1 b.2)) :=
      hF.comp (measurable_fst.prodMk hB)
    have hn (z : ℂ) : (∫⁻ v, F (z, v) ∂bridgeLaw μ h x z) =
        ∫⁻ w, F (z, bridgePath h x z w) ∂μ := by
      have hEval : Measurable (fun v : PlanarPath => F (z, v)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      rw [bridgeLaw]
      exact lintegral_map hEval (measurable_bridgePath h x z)
    simp_rw [hn]
    exact hG.lintegral_prod_right'
  calc
    _ = ∫⁻ w, f (w 1, p w) ∂μ := lintegral_congr fun w => by rw [show f (w 1, p w) =
        F (e (w 1), A (w 1, p w)) from rfl, hMotion]
    _ = ∫⁻ b, f b ∂ν.prod ρ := by
      rw [← lintegral_map hf (hEnd.prodMk hp), hJoint]
    _ = ∫⁻ z, (∫⁻ v, f (z, v) ∂ρ) ∂ν := lintegral_prod _ hf.aemeasurable
    _ = _ := by
      rw [lintegral_map hOuter he]
      exact lintegral_congr hFib

#print axioms lintegral_motion_terminal_joint

end BrownianWinding

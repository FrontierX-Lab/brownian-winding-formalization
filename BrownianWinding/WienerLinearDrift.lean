import BrownianWinding.EndpointIndependence
import BrownianWinding.EndpointLaw
import BrownianWinding.GaussianHeatDensity
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- Add a deterministic linear drift without changing the initial value. -/
noncomputable def addLinearDrift (u : ℂ) (w : PlanarPath) : PlanarPath :=
  ⟨fun t => (t : ℝ) • u + w t, by fun_prop⟩

theorem measurable_addLinearDrift : Measurable (fun p : ℂ × PlanarPath => addLinearDrift p.1 p.2) :=
  measurable_reattachTerminal

/-- A nondegenerate centered planar Gaussian is equivalent to planar area. -/
theorem volume_absolutelyContinuous_gaussianIncrement (v : ℝ≥0) (hv : v ≠ 0) :
    (volume : Measure ℂ) ≪ gaussianIncrement v := by
  rw [gaussianIncrement_density v hv]
  apply withDensity_absolutelyContinuous'
  · apply Measurable.aemeasurable
    unfold planarGaussianDensity
    fun_prop
  · apply Filter.Eventually.of_forall
    intro y
    apply ne_of_gt
    unfold planarGaussianDensity
    have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
    positivity

/-- Translating the terminal Gaussian changes the total path law by an
absolutely continuous measure, since the independent residual is unchanged. -/
theorem wiener_addLinearDrift_absolutelyContinuous {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (u : ℂ) : μ.map (addLinearDrift u) ≪ μ := by
  letI := hμ.probability
  let r := bridgePath 1 0 0
  let ρ := μ.map r
  let E := fun w : PlanarPath => w 1
  let γ := gaussianIncrement 1
  let S := fun p : ℂ × PlanarPath => (u + p.1, p.2)
  have hr : Measurable r := measurable_pinnedResidual
  have he : Measurable E := ContinuousMap.measurable_eval 1
  have hS : Measurable S := (measurable_const.add measurable_fst).prodMk measurable_snd
  have hd : Measurable (addLinearDrift u) :=
    measurable_addLinearDrift.comp (measurable_const.prodMk measurable_id)
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure γ := by
    rw [show γ = μ.map E from (wiener_terminal_law hμ).symm]
    exact (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have hJoint : μ.map (fun w => (E w, r w)) = γ.prod ρ := by
    simpa only [E, r, ρ, γ, wiener_terminal_law hμ] using
      (wiener_terminal_indep_pinnedResidual hμ).map_prod_eq_prod_map_map he.aemeasurable hr.aemeasurable
  have hID : reattachTerminal ∘ (fun w => (E w, r w)) = id := by
    funext w
    exact (reattachTerminal_apply_pinnedResidual (w 1) w).trans (bridgePath_at_own_terminal w)
  have hShift : reattachTerminal ∘ S = addLinearDrift u ∘ reattachTerminal := by
    funext p
    ext t
    change (t : ℝ) • (u + p.1) + p.2 t = (t : ℝ) • u + ((t : ℝ) • p.1 + p.2 t)
    rw [smul_add, add_assoc]
  have hRef : (γ.prod ρ).map reattachTerminal = μ := by
    rw [← hJoint, Measure.map_map measurable_reattachTerminal (he.prodMk hr), hID, Measure.map_id]
  have hSprod : (γ.prod ρ).map S = (γ.map (u + ·)).prod ρ := by
    have hAdd : Measurable (fun a : ℂ => u + a) := measurable_const.add measurable_id
    have hProdMap : Prod.map (fun a : ℂ => u + a) (id : PlanarPath → PlanarPath) = S := rfl
    rw [← hProdMap, ← Measure.map_prod_map γ ρ hAdd measurable_id, Measure.map_id]
  have hAC : γ.map (u + ·) ≪ γ := by
    refine Measure.AbsolutelyContinuous.trans ?_ (volume_absolutelyContinuous_gaussianIncrement 1 one_ne_zero)
    rw [show γ = gaussianIncrement 1 from rfl, translated_gaussianIncrement_density _ one_ne_zero]
    exact withDensity_absolutelyContinuous _ _
  have h := (hAC.prod (Measure.AbsolutelyContinuous.rfl : ρ ≪ ρ)).map measurable_reattachTerminal
  rw [← hSprod, Measure.map_map measurable_reattachTerminal hS, hShift,
    ← Measure.map_map hd measurable_reattachTerminal, hRef] at h
  exact h

#print axioms volume_absolutelyContinuous_gaussianIncrement
#print axioms wiener_addLinearDrift_absolutelyContinuous

end BrownianWinding

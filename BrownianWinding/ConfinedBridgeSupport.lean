import BrownianWinding.MeshEstimates

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- Each mesh bridge is a probability law. -/
theorem probability_meshBridgeLaw (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {n : ℕ} (z : Vertices n) (i : Fin (meshSize n)) : IsProbabilityMeasure (meshBridgeLaw μ z i) := by
  letI := hμ.probability
  unfold meshBridgeLaw bridgeLaw
  exact ⟨by rw [Measure.map_apply (measurable_bridgePath _ _ _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Normalizing a mesh bridge on a confinement event of positive mass preserves total mass one. -/
theorem probability_confinedBridgeLaw (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {n : ℕ} (κ : ℝ) (z : Vertices n) (i : Fin (meshSize n))
    (hPos : meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0) :
    IsProbabilityMeasure (confinedBridgeLaw μ κ z i) := by
  letI := probability_meshBridgeLaw μ hμ z i
  unfold confinedBridgeLaw
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hPos (measure_ne_top _ _)

/-- The normalized confinement law is absolutely continuous with respect to the restricted law. -/
theorem confinedBridgeLaw_absolutelyContinuous_restrict (μ : Measure PlanarPath)
    {n : ℕ} (κ : ℝ) (z : Vertices n) (i : Fin (meshSize n)) :
    confinedBridgeLaw μ κ z i ≪
      (meshBridgeLaw μ z i).restrict (staysIn (confinementDisk κ z i)) := by
  unfold confinedBridgeLaw
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

/-- Conditioning preserves almost-sure properties of the original mesh bridge. -/
theorem confinedBridgeLaw_absolutelyContinuous (μ : Measure PlanarPath)
    {n : ℕ} (κ : ℝ) (z : Vertices n) (i : Fin (meshSize n)) :
    confinedBridgeLaw μ κ z i ≪ meshBridgeLaw μ z i :=
  (confinedBridgeLaw_absolutelyContinuous_restrict μ κ z i).trans Measure.absolutelyContinuous_restrict

/-- A mesh bridge has its specified endpoints almost surely. -/
theorem ae_meshBridgeLaw_endpoints (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {n : ℕ} (z : Vertices n) (i : Fin (meshSize n)) :
    ∀ᵐ w ∂meshBridgeLaw μ z i, w 0 = z i.castSucc ∧ w 1 = z i.succ := by
  unfold meshBridgeLaw bridgeLaw
  have hE : MeasurableSet {w : PlanarPath | w 0 = z i.castSucc ∧ w 1 = z i.succ} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 1) measurable_const)
  apply (ae_map_iff (measurable_bridgePath _ _ _).aemeasurable hE).2
  filter_upwards [hμ.startsAtZero] with w hw
  exact ⟨bridgePath_zero _ _ _ _ hw, bridgePath_one _ _ _ _⟩

#print axioms probability_meshBridgeLaw
#print axioms probability_confinedBridgeLaw
#print axioms ae_meshBridgeLaw_endpoints

end BrownianWinding

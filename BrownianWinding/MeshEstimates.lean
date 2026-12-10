import BrownianWinding.MeshWindingEventually
import BrownianWinding.WienerSampledAngleTail
import BrownianWinding.MeshCore
import BrownianWinding.MeshGrid
import BrownianWinding.MeshOverlapHalf
import BrownianWinding.MeshOverlapScales
import BrownianWinding.MeshRangeIncrements
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import BrownianWinding.GaussianWalkKac
import BrownianWinding.GaussianWalkPotential
import BrownianWinding.MeshDisintegration
import BrownianWinding.BridgeKernel
import BrownianWinding.ConfinementGeneric
import BrownianWinding.MeshWindingEstimates

/-! Mesh disintegration and the removal of bridge confinement. -/

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

/-- The regular conditional law of the mesh restrictions given the vertices
is the product of the corresponding bridge laws. -/
theorem meshBridgeDisintegration (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (n : ℕ) (hn : 3 ≤ n) (loop : Bool)
    (F : Vertices n → (Fin (meshSize n) → PlanarPath) → ℝ)
    (hF : Measurable (fun p : Vertices n × (Fin (meshSize n) → PlanarPath) => F p.1 p.2))
    (hBound : ∃ K : ℝ, ∀ z w, |F z w| ≤ K) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    (∫ w, F (meshVertices w n) (meshRestriction w) ∂P) =
      ∫ z, (∫ w, F z w ∂Measure.pi (meshBridgeLaw μ z))
        ∂Measure.map (fun w => meshVertices w n) P :=
  meshBridgeDisintegration_proof μ hμ n hn loop F hF hBound

/-- Separately conditioning each independent bridge changes event probabilities
by at most the sum of the coordinate exit probabilities. -/
theorem confinedProduct_event_error (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {n : ℕ} (z : Vertices n) (κ : ℝ) (A : Set (Fin (meshSize n) → PlanarPath))
    (hA : MeasurableSet A)
    (hPositive : ∀ i : Fin (meshSize n),
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0) :
    |(Measure.pi (meshBridgeLaw μ z)).real A - (confinedProductLaw μ κ z).real A| ≤
      ∑ i : Fin (meshSize n), (meshBridgeLaw μ z i).real (staysIn (confinementDisk κ z i))ᶜ := by
  letI : IsProbabilityMeasure μ := hμ.probability
  letI : ∀ i : Fin (meshSize n), IsProbabilityMeasure (meshBridgeLaw μ z i) := fun i => by
    unfold meshBridgeLaw bridgeLaw
    exact ⟨by rw [Measure.map_apply (measurable_bridgePath _ _ _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hMeas (i : Fin (meshSize n)) : MeasurableSet (staysIn (confinementDisk κ z i)) :=
    measurableSet_staysIn_ball _ _
  exact pi_normalizeRestrict_event_error (meshBridgeLaw μ z)
    (fun i => staysIn (confinementDisk κ z i)) hMeas hPositive hA

end BrownianWinding

import BrownianWinding.WeightedSectorError
import BrownianWinding.SectorRateCore

namespace BrownianWinding

open Filter MeasureTheory
open scoped Topology NNReal

/-- The weak convergence conclusion tests all bounded continuous functions on
one full-probability event; the rate applies to each fixed Lipschitz test. -/
def HasOccupationAsymptotics (P : Measure PlanarPath) (c : Convention) (h : ℝ) : Prop :=
  (∀ᵐ w ∂P, ∀ f : BoundedContinuousFunction ℂ ℝ,
    Tendsto (fun n : ℤ => ∫ y, f y ∂sectorMeasure c w n)
      highLevels (𝓝 (∫ y, f y ∂occupationMeasure h w))) ∧
  (∀ (f : BoundedContinuousFunction ℂ ℝ) (L : ℝ≥0), LipschitzWith L f →
    HasSectorRate P (weightedSectorError c h f))

end BrownianWinding

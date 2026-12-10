import BrownianWinding.ConfinedWeightedConcentration
import BrownianWinding.OccupationMeasureFacts

namespace BrownianWinding

open scoped BoundedContinuousFunction

open MeasureTheory

noncomputable def weightedSectorError (c : Convention) (h : ℝ)
    (f : ℂ → ℝ) (n : ℤ) (w : PlanarPath) : ℝ :=
  (∫ y, f y ∂sectorMeasure c w n) - ∫ y, f y ∂occupationMeasure h w

theorem measurable_weightedSectorError (c : Convention) (h : ℝ) (f : ℂ →ᵇ ℝ) (n : ℤ) :
    Measurable (weightedSectorError c h f n) :=
  (measurable_sectorMeasureIntegral c n f f.continuous.measurable).sub
    (measurable_occupation_integral h f)

end BrownianWinding

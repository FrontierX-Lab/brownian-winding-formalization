import BrownianWinding.WienerCoordinateMaximal

namespace BrownianWinding.External

open MeasureTheory
open scoped ENNReal

/-- The one-dimensional Wiener supremum bound, applied to either coordinate.
Absolute maximum estimate at time one from van Zanten, An Introduction
to Stochastic Processes in Continuous Time, Theorem 2.4.3, p. 42. -/
theorem wiener_coordinate_sup_tail (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) (imaginary : Bool) {a : ℝ} (ha : 0 ≤ a) :
    μ {w | ∃ t : unitInterval, a ≤ |if imaginary then (w t).im else (w t).re|} ≤
      ENNReal.ofReal (2 * Real.exp (-a ^ 2 / 2)) := by
  exact BrownianWinding.wiener_coordinate_sup_tail_complete μ hμ imaginary ha

#print axioms wiener_coordinate_sup_tail

end BrownianWinding.External

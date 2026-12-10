import BrownianWinding.EndpointLaw
import BrownianWinding.EndpointIndependence

namespace BrownianWinding

open MeasureTheory

/-- Disintegrate the actual unit-time planar Wiener law over its Gaussian terminal point. -/
theorem integral_wiener_disintegrate_terminal {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (F : PlanarPath → ℝ) (hF : Measurable F)
    (hInt : Integrable F μ) :
    (∫ w, F w ∂μ) =
      ∫ z, (∫ v, F v ∂bridgeLaw μ 1 0 z) ∂gaussianIncrement 1 :=
  integral_wiener_eq_terminal_bridge_integral hμ (wiener_terminal_indep_pinnedResidual hμ)
    F hF hInt

#print axioms integral_wiener_disintegrate_terminal

end BrownianWinding

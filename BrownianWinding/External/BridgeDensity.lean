import BrownianWinding.LiftedDensityFromGrid
import BrownianWinding.Paths
import BrownianWinding.G2.BesselKernel

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BrownianWinding

/-- Equation (2.3), expressed as the pushforward of Wiener measure to
terminal radius and total lifted angular increment. Polar area has the factor `r'`. -/
theorem liftedEndpointLaw_eq_density {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x y : ℂ} (hh : 0 < h) (hxy : x ≠ y) :
    Measure.map (fun w : PlanarPath =>
      let path : PlanarPath := ⟨fun t => x + (motionPath h w) t, by fun_prop⟩
      (‖path 1 - y‖, angularIncrement path y)) μ =
    (volume : Measure (ℝ × ℝ)).withDensity (fun p =>
      if 0 < p.1 then ENNReal.ofReal (p.1 * liftedEndpointDensity h ‖x - y‖ p.1 p.2) else 0) := by
  exact liftedEndpointLaw_eq_density_from_grid hμ hh hxy

end BrownianWinding

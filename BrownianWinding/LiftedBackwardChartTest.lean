import BrownianWinding.LiftedBackwardChartSmooth
import BrownianWinding.LiftedBackwardTest

namespace BrownianWinding

/-- A step inside the normalized chart evaluates the lifted test with its
principal angle increment and the phase carried from the path prefix. -/
theorem liftedBackwardTest_eq_centeredLaplaceChart {ξ rate T s θ : ℝ} {c d : ℂ}
    (hd : ‖d‖ < ‖c‖) :
    liftedBackwardTest ξ rate T (s, c + d, θ + Complex.arg ((c + d) / c)) =
      Complex.exp ((↑(ξ * θ) : ℂ) * Complex.I) *
        centeredLiftedBackwardLaplaceChart ξ rate T (s, c, d) := by
  rw [liftedBackwardTest_angle_add]
  congr 1
  rw [liftedBackwardTest, centeredLiftedBackwardLaplaceChart_eq hd,
    Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  ring

end BrownianWinding

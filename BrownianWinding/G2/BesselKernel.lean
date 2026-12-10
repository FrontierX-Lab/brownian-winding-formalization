import BrownianWinding.Paths
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

noncomputable section

open MeasureTheory Set

namespace BrownianWinding

/-- Series for the modified Bessel function `I_ν(u)`, for nonnegative order and positive `u`. -/
def besselIFirst (ν u : ℝ) : ℝ :=
  ∑' j : ℕ, (u / 2) ^ (2 * (j : ℝ) + ν) /
    ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))

/-- Joint density in polar area coordinates on the lifted plane, equation (2.3). -/
def liftedEndpointDensity (h r r' θ : ℝ) : ℝ :=
  Real.exp (-(r ^ 2 + r' ^ 2) / (2 * h)) / (Real.pi * h) *
    ∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * besselIFirst ν (r * r' / h)

end BrownianWinding

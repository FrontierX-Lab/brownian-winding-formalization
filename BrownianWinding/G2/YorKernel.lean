import BrownianWinding.BridgeKernel
import BrownianWinding.Paths

namespace BrownianWinding.External

open MeasureTheory Set

/-- Yor's function Φ in (5.3), in the equivalent form with its numerator
inside the integral. Only nonzero arguments are used below. -/
noncomputable def yorPhi (u a : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ s in Ioi (0 : ℝ),
    Real.exp (-u * Real.cosh s) * (a / (s ^ 2 + a ^ 2))

end BrownianWinding.External

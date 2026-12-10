import BrownianWinding.BridgeKernel
import BrownianWinding.G2.SchlafliOrderContinuity

namespace BrownianWinding

open MeasureTheory Set

/-- The positive-argument Bessel representations used in the paper,
DLMF 10.25.2, 10.32.4, and the order-zero instance of 10.32.9. -/
theorem besselRepresentations {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    (besselIFirst ν u = ∑' j : ℕ, (u / 2) ^ (2 * (j : ℝ) + ν) /
      ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) ∧
    (besselIFirst ν u = (1 / Real.pi) *
      (∫ t in Icc (0 : ℝ) Real.pi, Real.exp (u * Real.cos t) * Real.cos (ν * t)) -
      (Real.sin (Real.pi * ν) / Real.pi) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t - ν * t))) ∧
    (besselKZero u = ∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t)) :=
  ⟨rfl, besselIFirst_eq_schlafli_abelform hν hu, rfl⟩

end BrownianWinding

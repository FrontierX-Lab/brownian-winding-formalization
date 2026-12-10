import BrownianWinding.MainResult
import BrownianWinding.MeshTailBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace BrownianWinding

open MeasureTheory
open scoped ENNReal

/-- The original-process estimate (7.2) supplies the arbitrary polynomial
tails required by the moment and Borel–Cantelli reductions. -/
theorem singleLevelPolynomialTail (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (c : Convention) (loop : Bool) :
    ∀ β : ℝ, 0 < β → ∃ K > 0, ∃ J > 0, ∀ n : ℤ,
      3 ≤ n.natAbs →
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | K * sectorRate n.natAbs < |areaError c 1 n w|} ≤
        ENNReal.ofReal (J * (n.natAbs : ℝ) ^ (-β)) := by
  intro β hβ
  obtain ⟨C, hC, hPoly⟩ := singleLevelTail μ hμ c loop β hβ
  obtain ⟨D, hD, hExp⟩ := meshExponentialTail_le_rpow hC β
  refine ⟨C, hC, C + 2 * D, by positivity, ?_⟩
  intro n hn
  have hnR : 3 ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
  refine (hPoly n hn).trans (ENNReal.ofReal_le_ofReal ?_)
  have hA := hExp (n.natAbs : ℝ) hnR
  rw [show -((n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C) =
      -(n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C by ring] at hA
  nlinarith only [hA]

#print axioms meshExponentialTail_le_rpow
#print axioms singleLevelPolynomialTail

end BrownianWinding

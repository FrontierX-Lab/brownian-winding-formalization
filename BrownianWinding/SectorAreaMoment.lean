import BrownianWinding.SectorMomentsFromRadius
import BrownianWinding.WienerSupMoments
import Mathlib.MeasureTheory.Function.LpSpace.Basic

namespace BrownianWinding

open MeasureTheory
open scoped ENNReal

/-- The coarse moment estimate (7.3) for the original loop and motion laws. -/
theorem sectorArea_moment_bound (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ p > 0, ∃ C > 0, ∀ (loop : Bool) (c : Convention) (k : ℤ), 2 ≤ k.natAbs →
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      MemLp (areaError c 1 k) (ENNReal.ofReal (2 * p)) P ∧
        eLpNorm (areaError c 1 k) (ENNReal.ofReal (2 * p)) P ≤
          ENNReal.ofReal (C * (k : ℝ) ^ 2) := by
  apply sectorArea_moment_bound_of_wiener_radius μ hμ
  intro p hp
  have hPath := wiener_path_memLp μ hμ (p := 2 * (2 * p)) (by positivity)
  have hPower := hPath.norm_rpow_div (ENNReal.ofReal (2 : ℝ))
  rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    show (2 * (2 * p)) / 2 = 2 * p by ring] at hPower
  simpa only [id_eq, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two] using hPower

end BrownianWinding

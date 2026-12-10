import BrownianWinding.MeshGoodOrigin
import BrownianWinding.MeshTailAssembly
import BrownianWinding.MeshEstimates
import BrownianWinding.ConfinedMeanRates

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- Equation (7.2) on the original path law. The two remaining inputs are the
exact polygon winding tail and the conditional mean with a fixed range threshold. -/
theorem singleLevelTail_of_winding_and_conditional_mean (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) (hWinding : MeshWindingTail μ)
    (hMean : ∀ (B : ℝ), 0 < B → ∀ κ : ℝ, 2048 ≤ κ →
      ∃ C > 0, ∀ (k : ℤ), 3 ≤ k.natAbs → ∀ z : Vertices k.natAbs,
        GoodMesh κ B z → ∀ c : Convention,
          |2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k - 1| ≤ C * sectorRate k.natAbs) :
    ∀ (c : Convention) (loop : Bool) (β : ℝ), 0 < β → ∃ C > 0, ∀ n : ℤ,
      3 ≤ n.natAbs →
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | C * sectorRate n.natAbs < |areaError c 1 n w|} ≤
        ENNReal.ofReal (C * (n.natAbs : ℝ) ^ (-β) +
          2 * Real.exp (-(n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C)) := by
  refine singleLevelTail_of_joint_mesh_estimates μ hμ ?_ ?_
  · intro c loop β hβ
    let κ := max 2048 (128 * (β + 15))
    have hκExit : 128 * (β + 15) ≤ κ := le_max_right _ _
    have hκMean : 2048 ≤ κ := le_max_left _ _
    have hκRange : 128 * (β + 10) ≤ κ := by linarith only [hκExit]
    obtain ⟨K, hK, hEvent⟩ :=
      goodMeshProbability_at_range_of_winding μ hμ hWinding β hβ κ hκRange
    obtain ⟨M, hM, hMu⟩ := hMean K hK κ hκMean
    refine ⟨κ, K, M, hκExit, hK, hM, ?_⟩
    intro k hk
    obtain ⟨E, hE, hBad, hGood⟩ := hEvent k.natAbs hk loop
    exact ⟨K, E, hE, hBad, hGood, fun z hz => hMu k hk z (hGood z hz) c⟩
  · intro n hn κ hκ B z hz i
    exact meshBridgeExit_le_128 μ hμ hz i

end BrownianWinding

import BrownianWinding.MeshGoodOrigin
import BrownianWinding.ConfinedConditionalMean
import BrownianWinding.MeshCore
import BrownianWinding.ConfinedConcentration

namespace BrownianWinding

open Set MeasureTheory
open scoped ENNReal NNReal

/-- Lemma 5.1. The event is given as the inverse image of a measurable set of
vertex configurations before taking the probability under either law. -/
theorem goodMeshProbability (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ β : ℝ, 0 < β → ∃ κ > 0, ∃ C > 0, ∀ (n : ℕ), 3 ≤ n → ∀ loop : Bool,
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      ∃ E : Set (Vertices n), MeasurableSet E ∧
        P ((fun w => meshVertices w n) ⁻¹' E)ᶜ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-β)) ∧
        ∀ z ∈ E, GoodMesh κ C z := by
  exact goodMeshProbability_of_winding μ hμ (meshWindingProbability μ hμ)

/-- Proposition 6.1 on good vertex configurations. The input `μ` is the
standard Wiener law, before conditioning or confinement. -/
theorem confinedConditionalMean (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ B : ℝ, 0 < B → ∃ κ₀ > 0, ∀ κ : ℝ, κ₀ ≤ κ → ∃ C > 0,
      ∀ (k : ℤ), 3 ≤ k.natAbs → ∀ z : Vertices k.natAbs,
      GoodMesh κ B z → ∀ c : Convention,
        |2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k - 1| ≤
          C * sectorRate k.natAbs := by
  intro B hB
  exact ⟨2048, by norm_num, fun κ hκ =>
    confinedConditionalMean_uniformRange μ hμ B hB κ hκ⟩

end BrownianWinding

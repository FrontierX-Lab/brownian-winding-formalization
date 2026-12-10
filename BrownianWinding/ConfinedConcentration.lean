import BrownianWinding.ConfinedWeightedConcentration

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- Bounded differences gives (7.1) for the confined mesh bridge law. -/
theorem confinedConcentration {k : ℤ} (hk : 3 ≤ k.natAbs)
    (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) {κ B : ℝ} (hκ : 0 < κ)
    (z : Vertices k.natAbs) (hz : GoodMesh κ B z) (c : Convention) (a : ℝ) (ha : 0 < a) :
    confinedProductLaw μ κ z {w | a < |2 * Real.pi * (k : ℝ) ^ 2 *
        (sectorArea c (glueMesh z w) k - confinedAreaMean μ κ z c k)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(a ^ 2 * meshSize k.natAbs) /
        (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * (meshRange κ k.natAbs) ^ 4))) := by
  have hScale : 0 ≤ 2 * Real.pi * (k : ℝ) ^ 2 := by positivity
  have hTest (w : Fin (meshSize k.natAbs) → PlanarPath) :
      (∫ y, (1 : ℝ) ∂sectorMeasure c (glueMesh z w) k) =
        (2 * Real.pi * (k : ℝ) ^ 2) * sectorArea c (glueMesh z w) k := by
    rw [sectorMeasure, integral_smul_measure, ENNReal.toReal_ofReal hScale, smul_eq_mul]
    simp [Measure.real, sectorArea]
  have h := confinedWeightedConcentration hk μ hμ hκ z hz c
    (fun _ => 1) measurable_const zero_lt_one (fun _ => by simp) a ha.le
  dsimp only at h
  simpa only [hTest, integral_const_mul, confinedAreaMean, ← mul_sub, one_pow, mul_one] using h

#print axioms confinedConcentration

end BrownianWinding

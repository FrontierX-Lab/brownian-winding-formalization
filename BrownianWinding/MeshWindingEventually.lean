import BrownianWinding.MeshCore

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- Extend the eventual winding estimate to every level at least three. -/
theorem meshWindingProbability_of_eventually (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (hW : ∀ β : ℝ, 0 < β → ∃ W > 0, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ loop : Bool,
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | ∃ y ∉ polygonTube (meshVertices w n), W * (Real.log n) ^ 2 <
        |(chordClosedIndex (meshPolygon (meshVertices w n)) y : ℝ)|} ≤
        ENNReal.ofReal (W * (n : ℝ) ^ (-β))) :
    ∀ β : ℝ, 0 < β → ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ loop : Bool,
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | ∃ y ∉ polygonTube (meshVertices w n), C * (Real.log n) ^ 2 <
        |(chordClosedIndex (meshPolygon (meshVertices w n)) y : ℝ)|} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-β)) := by
  intro β hβ
  obtain ⟨W, hW₀, N, hN, hTail⟩ := hW β hβ
  let K := W + (N : ℝ) ^ β
  have hWk : W ≤ K := le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨K, hW₀.trans_le hWk, ?_⟩
  intro n hn loop P
  by_cases hAbove : N ≤ n
  · have hEvent : {w | ∃ y ∉ polygonTube (meshVertices w n), K * (Real.log n) ^ 2 <
        |(chordClosedIndex (meshPolygon (meshVertices w n)) y : ℝ)|} ⊆
        {w | ∃ y ∉ polygonTube (meshVertices w n), W * (Real.log n) ^ 2 <
          |(chordClosedIndex (meshPolygon (meshVertices w n)) y : ℝ)|} := by
      rintro w ⟨y, hy, hw⟩
      exact ⟨y, hy, (mul_le_mul_of_nonneg_right hWk (sq_nonneg _)).trans_lt hw⟩
    exact (measure_mono hEvent).trans ((hTail n hAbove loop).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hWk (Real.rpow_nonneg (Nat.cast_nonneg _) _))))
  · letI := hμ.probability
    letI : IsProbabilityMeasure P := by
      cases loop
      · exact hμ.probability
      · exact (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2 inferInstance
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (lt_of_not_ge hAbove).le
    have hPow : (n : ℝ) ^ β ≤ (N : ℝ) ^ β := Real.rpow_le_rpow hn₀.le hnN hβ.le
    have hNK : (n : ℝ) ^ β ≤ K := hPow.trans (le_add_of_nonneg_left hW₀.le)
    have hAtLeast : 1 ≤ K * (n : ℝ) ^ (-β) := by
      calc
        1 = (n : ℝ) ^ β * (n : ℝ) ^ (-β) := by
          rw [← Real.rpow_add hn₀, add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right hNK (Real.rpow_nonneg hn₀.le _)
    exact (prob_le_one (μ := P)).trans (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hAtLeast)


end BrownianWinding

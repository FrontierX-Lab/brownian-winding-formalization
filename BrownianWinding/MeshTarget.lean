import BrownianWinding.GeometryCore

namespace BrownianWinding

private theorem targetIndex_sub_level_natAbs_le_one (w : PlanarPath) (c : Convention)
    (k : ℤ) (y : ℂ) : (targetIndex w c k y - k).natAbs ≤ 1 := by
  cases c with
  | chord => simp [targetIndex]
  | angle =>
    simp only [targetIndex]
    split_ifs <;> omega
  | werner => exact wernerTargetIndex_near w k y

/-- On a good configuration, the residual bridge-sum index is within one
plus the polygon-index bound of the corresponding signed winding level. -/
theorem meshTargetIndex_displacement {n : ℕ} {κ C : ℝ} {z : Vertices n}
    (hz : GoodMesh κ C z) (w : PlanarPath) (c : Convention) (k : ℤ) (y : ℂ)
    (hy : y ∉ polygonTube z) :
    |((targetIndex w c k y - chordClosedIndex (meshPolygon z) y - k : ℤ) : ℝ)| ≤
      C * (Real.log n) ^ 2 + 1 := by
  have hIndex := targetIndex_sub_level_natAbs_le_one w c k y
  have hReal : |((targetIndex w c k y - k : ℤ) : ℝ)| ≤ 1 := by
    have hCast : ((targetIndex w c k y - k).natAbs : ℝ) ≤ 1 := by exact_mod_cast hIndex
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hCast
  have hPolygon := hz.2.2.2.1 y hy
  push_cast
  rw [show (targetIndex w c k y : ℝ) - (chordClosedIndex (meshPolygon z) y : ℝ) - (k : ℝ) =
    ((targetIndex w c k y - k : ℤ) : ℝ) - (chordClosedIndex (meshPolygon z) y : ℝ) by
      push_cast
      ring]
  exact (abs_sub _ _).trans (by linarith)

#print axioms meshTargetIndex_displacement

end BrownianWinding

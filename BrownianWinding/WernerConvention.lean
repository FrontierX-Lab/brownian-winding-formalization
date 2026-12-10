import BrownianWinding.GeometryCore
import BrownianWinding.MainResult

namespace BrownianWinding

open MeasureTheory

/-- The closed target index for Werner's convention depends only on the
initial and terminal points and stays within one of the signed level. -/
theorem wernerSector_target (w : PlanarPath) (n : ℤ) (y : ℂ)
    (htrace : y ∉ pathTrace w) (hchord : y ∉ closingChord w) :
    (y ∈ sector .werner w n ↔ chordClosedIndex w y = targetIndex w .werner n y) ∧
    (targetIndex w .werner n y - n).natAbs ≤ 1 ∧
    (∀ v : PlanarPath, v 0 = w 0 → v 1 = w 1 →
      targetIndex v .werner n y = targetIndex w .werner n y) := by
  refine ⟨mem_sector_iff_targetIndex w .werner n y htrace hchord,
    wernerTargetIndex_near w n y, ?_⟩
  intro v h0 h1
  simp only [targetIndex, h0, h1]

/-- Remark 1.2. Theorems 1.1 and 1.6 both apply with Werner's initial-angle
convention, for the loop and for motion at any positive duration. -/
theorem wernerConventionAsymptotics (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    (HasSectorRate (bridgeLaw μ 1 0 0) (areaError .werner 1) ∧
      HasSectorRate μ (areaError .werner 1) ∧
      ∀ h : ℝ, 0 < h → HasSectorRate (Measure.map (motionPath h) μ) (areaError .werner h)) ∧
    (HasOccupationAsymptotics (bridgeLaw μ 1 0 0) .werner 1 ∧
      HasOccupationAsymptotics μ .werner 1 ∧
      ∀ h : ℝ, 0 < h → HasOccupationAsymptotics (Measure.map (motionPath h) μ) .werner h) := by
  obtain ⟨hLoop, hMotion, hScale⟩ := singleLevelAsymptotics μ hμ
  obtain ⟨hOccLoop, hOccMotion, hOccScale⟩ := singleSectorOccupation μ hμ
  exact ⟨⟨hLoop .werner, hMotion .werner, hScale .werner⟩,
    ⟨hOccLoop .werner, hOccMotion .werner, hOccScale .werner⟩⟩

end BrownianWinding

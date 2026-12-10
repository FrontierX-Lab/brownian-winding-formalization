import BrownianWinding.SectorAreaMoment
import BrownianWinding.WeightedSectorRate
import BrownianWinding.WeightedMotionScaling
import BrownianWinding.OccupationAsymptoticsCore

namespace BrownianWinding

open scoped BoundedContinuousFunction

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- The constant-one weighted error is literally the ordinary unit-time
normalized area error at every signed level. -/
theorem weightedSectorError_const_one (c : Convention) (n : ℤ) (w : PlanarPath) :
    weightedSectorError c 1 (1 : ℂ →ᵇ ℝ) n w = areaError c 1 n w := by
  have hOne : (fun z : ℂ => (1 : ℂ →ᵇ ℝ) z) = (fun _ => (1 : ℝ)) := by
    funext z
    simp
  have hSector : (sectorMeasure c w n).real univ =
      2 * Real.pi * (n : ℝ) ^ 2 * sectorArea c w n := by
    rw [sectorMeasure, Measure.real, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), sectorArea]
  have hOcc : (occupationMeasure 1 w).real univ = 1 := by
    rw [Measure.real, occupationMeasure_mass, ENNReal.ofReal_one, ENNReal.toReal_one]
  unfold weightedSectorError areaError
  change (∫ z, (1 : ℂ →ᵇ ℝ) z ∂sectorMeasure c w n) -
    (∫ z, (1 : ℂ →ᵇ ℝ) z ∂occupationMeasure 1 w) = _
  simp only [hOne, integral_const, smul_eq_mul, mul_one, hSector, hOcc]

/-- The common-event weak convergence step at unit duration. -/
def UnitOccupationWeakCriterion : Prop :=
  ∀ (P : Measure PlanarPath) (c : Convention),
    (∀ (f : ℂ →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L f →
      HasSectorRate P (weightedSectorError c 1 f)) →
    HasSectorRate P (areaError c 1) →
    ∀ᵐ w ∂P, ∀ f : ℂ →ᵇ ℝ,
      Tendsto (fun n : ℤ => ∫ y, f y ∂sectorMeasure c w n)
        highLevels (𝓝 (∫ y, f y ∂occupationMeasure 1 w))

/-- Assemble the exact statement of Theorem 1.6 from its weighted original-law
tail and the common-event weak convergence step at unit duration. -/
theorem singleSectorOccupation_of_originalInputs (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) (hTail : WeightedSectorTailInput μ)
    (hMoment : WeightedCoarseAreaMomentInput μ) (hWeak : UnitOccupationWeakCriterion) :
    (∀ c : Convention, HasOccupationAsymptotics (bridgeLaw μ 1 0 0) c 1) ∧
    (∀ c : Convention, HasOccupationAsymptotics μ c 1) ∧
    (∀ (c : Convention) (h : ℝ), 0 < h →
      HasOccupationAsymptotics (Measure.map (motionPath h) μ) c h) := by
  have hUnit (loop : Bool) (c : Convention) :
      HasOccupationAsymptotics (if loop then bridgeLaw μ 1 0 0 else μ) c 1 := by
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    have hTest (f : ℂ →ᵇ ℝ) (L : ℝ≥0) (hL : LipschitzWith L f) :
        HasSectorRate P (weightedSectorError c 1 f) :=
      weightedSectorRate_of_originalInputs μ hμ hTail hMoment c loop f L hL
    have hLipschitz : LipschitzWith 0 (1 : ℂ →ᵇ ℝ) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp
    have hOne : weightedSectorError c 1 (1 : ℂ →ᵇ ℝ) = areaError c 1 := by
      funext n w
      exact weightedSectorError_const_one c n w
    have hArea : HasSectorRate P (areaError c 1) := by
      rw [← hOne]
      exact hTest 1 0 hLipschitz
    exact ⟨hWeak P c hTest hArea, hTest⟩
  exact ⟨hUnit true, hUnit false, fun c h hh =>
    hasOccupationAsymptotics_motionPath c hh (hUnit false c)⟩

theorem singleSectorOccupation_of_weightedTail_and_weak (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) (hTail : WeightedSectorTailInput μ)
    (hWeak : UnitOccupationWeakCriterion) :
    (∀ c : Convention, HasOccupationAsymptotics (bridgeLaw μ 1 0 0) c 1) ∧
    (∀ c : Convention, HasOccupationAsymptotics μ c 1) ∧
    (∀ (c : Convention) (h : ℝ), 0 < h →
      HasOccupationAsymptotics (Measure.map (motionPath h) μ) c h) :=
  singleSectorOccupation_of_originalInputs μ hμ hTail (sectorArea_moment_bound μ hμ) hWeak

#print axioms singleSectorOccupation_of_originalInputs

end BrownianWinding

import BrownianWinding.MainResult
import BrownianWinding.PlanarWienerFromContinuousVersion
import BrownianWinding.WernerConvention

namespace BrownianWinding

open Filter MeasureTheory
open scoped ENNReal Topology

/-- Theorem 1.1 for the canonical Wiener measure and its rooted loop. -/
theorem wienerSingleLevelAsymptotics :
    let μ := planarWienerMeasure
    (∀ c : Convention, HasSectorRate (bridgeLaw μ 1 0 0) (areaError c 1)) ∧
    (∀ c : Convention, HasSectorRate μ (areaError c 1)) ∧
    (∀ (c : Convention) (h : ℝ), 0 < h →
      HasSectorRate (Measure.map (motionPath h) μ) (areaError c h)) :=
  singleLevelAsymptotics planarWienerMeasure isPlanarWienerLaw_planarWienerMeasure

/-- Corollary 1.3 for the canonical rooted Wiener loop. -/
theorem wienerLoopSectorMoments :
    let μ := planarWienerMeasure
      let P := bridgeLaw μ 1 0 0
      (∀ p : ℝ, 0 < p → Tendsto (fun n : ℤ => (n.natAbs : ℝ) ^ (2 * p) *
        ∫ w, (sectorArea .chord w n) ^ p ∂P) highLevels (𝓝 ((2 * Real.pi) ^ (-p)))) ∧
      (∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
        let r := (n : ℝ) ^ 4 * (∫ w, (sectorArea .chord w n) ^ 2 ∂P) -
          1 / (4 * Real.pi ^ 2)
        0 ≤ r ∧ r ≤ C * sectorRate n.natAbs ^ 2) :=
  loopSectorMoments planarWienerMeasure isPlanarWienerLaw_planarWienerMeasure

/-- Proposition 1.4 for the canonical planar Wiener measure. -/
theorem wienerMotionSectorMeans :
    let μ := planarWienerMeasure
    (∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      |(∫ w, 2 * Real.pi * (n : ℝ) ^ 2 * sectorArea .angle w n ∂μ) -
        (1 - 1 / (n : ℝ))| ≤ C / (n : ℝ) ^ 2 ∧
      |(∫ w, 2 * Real.pi * (n : ℝ) ^ 2 * sectorArea .chord w n ∂μ) - 1|
        ≤ C / (n : ℝ) ^ 2) ∧
    (∀ p : ℝ, 1 ≤ p → ∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      ENNReal.ofReal (1 / |(n : ℝ)| - C / (n : ℝ) ^ 2) ≤
        eLpNorm (areaError .angle 1 n) (ENNReal.ofReal p) μ) :=
  motionSectorMeans planarWienerMeasure isPlanarWienerLaw_planarWienerMeasure

/-- Corollary 1.5 for the canonical motion and loop. -/
theorem wienerCumulativeAsymptotics :
    let μ := planarWienerMeasure
      ∀ (loop : Bool), let P := if loop then bridgeLaw μ 1 0 0 else μ
      (∀ p : ℝ, 0 < p → ∃ C > 0, ∀ N : ℕ, 3 ≤ N →
        MemLp (cumulativeError N) (ENNReal.ofReal p) P ∧
        eLpNorm (cumulativeError N) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * sectorRate N)) ∧
      (∀ᵐ w ∂P, ∃ C > 0, ∃ M ≥ 3, ∀ N : ℕ, M ≤ N →
        |cumulativeError N w| ≤ C * sectorRate N) ∧
      (∃ C > 0, ∀ N : ℕ, 3 ≤ N →
        |(∫ w, 2 * Real.pi * N * cumulativeArea w N ∂P) -
          (1 + 1 / (2 * (N : ℝ)))| ≤ C / (N : ℝ) ^ 2) ∧
      (∀ p : ℝ, 1 ≤ p → ∃ C > 0, ∀ N : ℕ, 3 ≤ N →
        ENNReal.ofReal (1 / (2 * (N : ℝ)) - C / (N : ℝ) ^ 2) ≤
          eLpNorm (cumulativeError N) (ENNReal.ofReal p) P) :=
  cumulativeAsymptotics planarWienerMeasure isPlanarWienerLaw_planarWienerMeasure

/-- Theorem 1.6 for the canonical motion and loop, with the fixed-duration extension. -/
theorem wienerSingleSectorOccupation :
    let μ := planarWienerMeasure
    (∀ c : Convention, HasOccupationAsymptotics (bridgeLaw μ 1 0 0) c 1) ∧
    (∀ c : Convention, HasOccupationAsymptotics μ c 1) ∧
    (∀ (c : Convention) (h : ℝ), 0 < h →
      HasOccupationAsymptotics (Measure.map (motionPath h) μ) c h) :=
  singleSectorOccupation planarWienerMeasure isPlanarWienerLaw_planarWienerMeasure

/-- Remark 1.2 for the canonical motion and rooted loop. -/
theorem wienerWernerConventionAsymptotics :
    let μ := planarWienerMeasure
    (HasSectorRate (bridgeLaw μ 1 0 0) (areaError .werner 1) ∧
      HasSectorRate μ (areaError .werner 1) ∧
      ∀ h : ℝ, 0 < h → HasSectorRate (Measure.map (motionPath h) μ) (areaError .werner h)) ∧
    (HasOccupationAsymptotics (bridgeLaw μ 1 0 0) .werner 1 ∧
      HasOccupationAsymptotics μ .werner 1 ∧
      ∀ h : ℝ, 0 < h → HasOccupationAsymptotics (Measure.map (motionPath h) μ) .werner h) :=
  wernerConventionAsymptotics planarWienerMeasure isPlanarWienerLaw_planarWienerMeasure

#print axioms wienerSingleLevelAsymptotics
#print axioms wienerLoopSectorMoments
#print axioms wienerMotionSectorMeans
#print axioms wienerCumulativeAsymptotics
#print axioms wienerSingleSectorOccupation
#print axioms wienerWernerConventionAsymptotics

end BrownianWinding

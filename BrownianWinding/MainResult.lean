import BrownianWinding.LoopSectorMomentAssembly
import BrownianWinding.CumulativeAsymptoticsFromEstimates
import BrownianWinding.LoopRadialYor
import BrownianWinding.OccupationFromWeightedRates
import BrownianWinding.WeightedSectorTail
import BrownianWinding.SingleLevelTailFromMesh
import BrownianWinding.ConfinedConditionalMean
import BrownianWinding.MotionMeanKernel
import BrownianWinding.Paths
import BrownianWinding.SectorAreaMoment
import BrownianWinding.SectorRateCore
import BrownianWinding.SingleLevelAsymptoticsFromEstimates
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.NormNum

namespace BrownianWinding

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

/-- Equation (7.2) for the original measure, in all single-level conventions. -/
theorem singleLevelTail (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ (c : Convention) (loop : Bool) (β : ℝ), 0 < β → ∃ C > 0, ∀ n : ℤ,
      3 ≤ n.natAbs →
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | C * sectorRate n.natAbs < |areaError c 1 n w|} ≤
        ENNReal.ofReal (C * (n.natAbs : ℝ) ^ (-β) +
          2 * Real.exp (-(n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C)) := by
  exact singleLevelTail_of_winding_and_conditional_mean μ hμ (meshWindingProbability μ hμ)
    (confinedConditionalMean_uniformRange μ hμ)

/-- Theorem 1.1 for the unit loop and motion, and its fixed-duration
motion extension. The constants and exceptional event can depend on
the fixed duration. -/
theorem singleLevelAsymptotics (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    (∀ c : Convention, HasSectorRate (bridgeLaw μ 1 0 0) (areaError c 1)) ∧
    (∀ c : Convention, HasSectorRate μ (areaError c 1)) ∧
    (∀ (c : Convention) (h : ℝ), 0 < h →
      HasSectorRate (Measure.map (motionPath h) μ) (areaError c h)) := by
  exact singleLevelAsymptotics_of_estimates μ hμ
    (singleLevelTail μ hμ) (sectorArea_moment_bound μ hμ)

/-- Corollary 1.3, including its nonnegative second-moment remainder. -/
theorem loopSectorMoments (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    let P := bridgeLaw μ 1 0 0
    (∀ p : ℝ, 0 < p → Tendsto (fun n : ℤ => (n.natAbs : ℝ) ^ (2 * p) *
      ∫ w, (sectorArea .chord w n) ^ p ∂P) highLevels (𝓝 ((2 * Real.pi) ^ (-p)))) ∧
    (∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      let r := (n : ℝ) ^ 4 * (∫ w, (sectorArea .chord w n) ^ 2 ∂P) -
        1 / (4 * Real.pi ^ 2)
      0 ≤ r ∧ r ≤ C * sectorRate n.natAbs ^ 2) := by
  have hRate := (singleLevelAsymptotics μ hμ).1 .chord
  exact loopSectorMoments_of_rate_and_mean μ hμ hRate
    (fun n hn => loopChordSectorArea_mean μ hμ (n := n) (by omega))

/-- Proposition 1.4, with the signed first correction for angular sectors. -/
theorem motionSectorMeans (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    (∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      |(∫ w, 2 * Real.pi * (n : ℝ) ^ 2 * sectorArea .angle w n ∂μ) -
        (1 - 1 / (n : ℝ))| ≤ C / (n : ℝ) ^ 2 ∧
      |(∫ w, 2 * Real.pi * (n : ℝ) ^ 2 * sectorArea .chord w n ∂μ) - 1|
        ≤ C / (n : ℝ) ^ 2) ∧
    (∀ p : ℝ, 1 ≤ p → ∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      ENNReal.ofReal (1 / |(n : ℝ)| - C / (n : ℝ) ^ 2) ≤
        eLpNorm (areaError .angle 1 n) (ENNReal.ofReal p) μ) := by
  exact motionSectorMeans_core μ hμ

/-- Corollary 1.5 for the chord-closed sectors of motion and loop. -/
theorem cumulativeAsymptotics (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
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
        eLpNorm (cumulativeError N) (ENNReal.ofReal p) P) := by
  have hRate := singleLevelAsymptotics μ hμ
  obtain ⟨C, hC, hMotion⟩ := (motionSectorMeans μ hμ).1
  exact cumulativeAsymptotics_of_rates_and_means μ hμ (hRate.1 .chord) (hRate.2.1 .chord)
    ⟨C, hC, fun n hn => (hMotion n hn).2⟩
    (fun n hn => loopChordSectorArea_mean μ hμ (n := n) (by omega))

/-- The original-law concentration estimate in §8 for each fixed
bounded Lipschitz test function. -/
theorem weightedSectorTail (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ (c : Convention) (loop : Bool) (f : BoundedContinuousFunction ℂ ℝ)
      (L : ℝ≥0), LipschitzWith L f → ∀ β : ℝ, 0 < β → ∃ C > 0, ∀ n : ℤ,
        3 ≤ n.natAbs →
        let P := if loop then bridgeLaw μ 1 0 0 else μ
        P {w | C * sectorRate n.natAbs < |weightedSectorError c 1 f n w|} ≤
          ENNReal.ofReal (C * (n.natAbs : ℝ) ^ (-β) +
            2 * Real.exp (-(n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C)) := by
  exact weightedSectorTail_of_winding μ hμ (meshWindingProbability μ hμ)

/-- Theorem 1.6 for the motion, the unit loop, and the fixed-duration motion
extension. -/
theorem singleSectorOccupation (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    (∀ c : Convention, HasOccupationAsymptotics (bridgeLaw μ 1 0 0) c 1) ∧
    (∀ c : Convention, HasOccupationAsymptotics μ c 1) ∧
    (∀ (c : Convention) (h : ℝ), 0 < h →
      HasOccupationAsymptotics (Measure.map (motionPath h) μ) c h) := by
  exact singleSectorOccupation_of_weightedTail_and_weak μ hμ (weightedSectorTail μ hμ)
    unitOccupationWeakCriterion_of_countableLipschitzTests

end BrownianWinding

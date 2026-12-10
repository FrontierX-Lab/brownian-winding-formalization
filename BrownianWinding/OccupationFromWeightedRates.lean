import BrownianWinding.CountableLipschitzTests
import BrownianWinding.OccupationMeasureFacts
import BrownianWinding.SectorRateLimits
import BrownianWinding.WeightedSectorMeasureFacts
import BrownianWinding.SingleSectorOccupationFromEstimates

namespace BrownianWinding

open scoped BoundedContinuousFunction

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

theorem hasOccupationAsymptotics_of_weightedRates {P : Measure PlanarPath} {c : Convention}
    {h : ℝ} (hh : 0 < h)
    (hWeighted : ∀ (f : ℂ →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L f →
      HasSectorRate P (weightedSectorError c h f)) (hArea : HasSectorRate P (areaError c h)) :
    HasOccupationAsymptotics P c h := by
  refine ⟨?_, hWeighted⟩
  apply ae_tendsto_all_boundedTests (fun w n => sectorMeasure c w n) (occupationMeasure h)
    (fun m : ℕ => Metric.closedBall (0 : ℂ) (m : ℝ))
  · exact fun _ => isCompact_closedBall _ _
  · filter_upwards [ae_tendsto_zero_of_hasSectorRate _ hArea] with w hw
    obtain ⟨m, hm⟩ := exists_nat_ge ‖w‖
    have hQ : IsFiniteMeasure (occupationMeasure h w) := by
      constructor
      rw [occupationMeasure_mass]
      exact ENNReal.ofReal_lt_top
    have hQMass : (occupationMeasure h w).real univ ≤ h + 1 := by
      rw [measureReal_def, occupationMeasure_mass, ENNReal.toReal_ofReal hh.le]
      linarith
    refine ⟨m, h + 1, by positivity, hQ, occupationMeasure_ae_mem_ball h w hm, hQMass, ?_⟩
    have hlarge : ∀ᶠ n : ℤ in highLevels, 2 ≤ n.natAbs :=
      (tendsto_comap : Tendsto Int.natAbs highLevels atTop).eventually (eventually_ge_atTop 2)
    filter_upwards [hlarge, hw.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn herr
    obtain ⟨hFin, hMass⟩ := sectorMeasure_mass c w n hn
    refine ⟨hFin, sectorMeasure_ae_mem_ball c w n hn hm, ?_⟩
    rw [hMass]
    unfold areaError at herr
    linarith only [herr]
  · intro f L hf
    filter_upwards [ae_tendsto_zero_of_hasSectorRate _ (hWeighted f L hf)] with w hw
    simpa [weightedSectorError, sub_add_cancel] using
      hw.add_const (∫ x, f x ∂occupationMeasure h w)

#print axioms hasOccupationAsymptotics_of_weightedRates

theorem unitOccupationWeakCriterion_of_countableLipschitzTests : UnitOccupationWeakCriterion := by
  intro P c hWeighted hArea
  exact (hasOccupationAsymptotics_of_weightedRates (show 0 < (1 : ℝ) by norm_num) hWeighted hArea).1

end BrownianWinding

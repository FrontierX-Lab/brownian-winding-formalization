import BrownianWinding.OccupationMeasureFacts
import BrownianWinding.RadiusBound

namespace BrownianWinding

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

theorem occupationMeasure_ae_mem_ball (h : ℝ) (w : PlanarPath) {R : ℝ}
    (hR : ‖w‖ ≤ R) : ∀ᵐ y ∂occupationMeasure h w, y ∈ Metric.closedBall 0 R := by
  rw [ae_iff]
  have hM : MeasurableSet (Metric.closedBall (0 : ℂ) R)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  change (occupationMeasure h w) (Metric.closedBall 0 R)ᶜ = 0
  have hz : w ⁻¹' (Metric.closedBall (0 : ℂ) R)ᶜ = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro s hs
    apply hs
    simpa only [Metric.mem_closedBall, dist_zero_right] using (w.norm_coe_le_norm s).trans hR
  rw [occupationMeasure, Measure.smul_apply, Measure.map_apply w.continuous.measurable hM, hz]
  simp

theorem sectorMeasure_mass (c : Convention) (w : PlanarPath) (n : ℤ) (hn : 2 ≤ n.natAbs) :
    IsFiniteMeasure (sectorMeasure c w n) ∧
      (sectorMeasure c w n).real univ = 2 * Real.pi * (n : ℝ) ^ 2 * sectorArea c w n := by
  have hfinite : (volume : Measure ℂ) (sector c w n) ≠ ∞ := by
    have hball := Complex.volume_closedBall (0 : ℂ) ‖w‖
    exact ((measure_mono (highSector_subset_radiusBall w c n hn)).trans_lt (hball ▸ by finiteness)).ne
  rw [sectorMeasure]
  constructor
  · refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite.lt_top
  · rw [measureReal_def, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), sectorArea]

theorem sectorMeasure_ae_mem_ball (c : Convention) (w : PlanarPath) (n : ℤ)
    (hn : 2 ≤ n.natAbs) {R : ℝ} (hR : ‖w‖ ≤ R) :
    ∀ᵐ y ∂sectorMeasure c w n, y ∈ Metric.closedBall 0 R := by
  rw [ae_iff]
  have hM : MeasurableSet (Metric.closedBall (0 : ℂ) R)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  change (sectorMeasure c w n) (Metric.closedBall 0 R)ᶜ = 0
  have hSubset : sector c w n ⊆ Metric.closedBall (0 : ℂ) R :=
    (highSector_subset_radiusBall w c n hn).trans (Metric.closedBall_subset_closedBall hR)
  have hz : (Metric.closedBall (0 : ℂ) R)ᶜ ∩ sector c w n = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    exact fun y hy => hy.1 (hSubset hy.2)
  rw [sectorMeasure, Measure.smul_apply, Measure.restrict_apply hM, hz]
  simp

end BrownianWinding

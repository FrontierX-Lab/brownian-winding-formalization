import BrownianWinding.ChordIndexContinuity
import BrownianWinding.MeshGrid
import BrownianWinding.MeshPolygonAngle
import BrownianWinding.RadiusBound
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Int

namespace BrownianWinding

open Filter Set
open scoped Topology

/-- A closed tube records all centers whose radius ball meets the polygon or its closure chord. -/
theorem closedBall_avoids_polygon_of_notMem_polygonTube {n : ℕ} (z : Vertices n) {y : ℂ}
    (hy : y ∉ polygonTube z) {q : ℂ} (hq : q ∈ Metric.closedBall y (tubeRadius n)) :
    q ∉ pathTrace (meshPolygon z) ∧ q ∉ closingChord (meshPolygon z) := by
  have hd : dist y q ≤ tubeRadius n := by
    rw [dist_comm y q]
    exact Metric.mem_closedBall.1 hq
  exact ⟨fun h => hy ⟨q, Or.inl h, hd⟩, fun h => hy ⟨q, Or.inr h, hd⟩⟩

/-- On the entire closed observation ball outside the polygon tube, the degree is constant. -/
theorem meshPolygon_index_eq_of_mem_closedBall {n : ℕ} (z : Vertices n) {y q : ℂ}
    (hy : y ∉ polygonTube z) (hq : q ∈ Metric.closedBall y (tubeRadius n)) :
    chordClosedIndex (meshPolygon z) y = chordClosedIndex (meshPolygon z) q := by
  let w := meshPolygon z
  let U := Metric.closedBall y (tubeRadius n)
  have hBall : IsPreconnected U := (convex_closedBall y (tubeRadius n)).isPreconnected
  have hRadius : 0 ≤ tubeRadius n := by unfold tubeRadius; positivity
  have hCenter : y ∈ U := Metric.mem_closedBall_self hRadius
  have hPair : Continuous (fun z' : ℂ => (w, z')) := continuous_const.prodMk continuous_id
  have hC : ContinuousOn (fun z' : ℂ => chordClosedIndex w z') U := by
    intro p hp
    obtain ⟨hTrace, hChord⟩ := closedBall_avoids_polygon_of_notMem_polygonTube z hy hp
    have hLocal := hPair.continuousAt.eventually (chordClosedIndex_eventually_eq (w, p) hTrace hChord)
    have hAt : ContinuousAt (fun z' : ℂ => chordClosedIndex w z') p :=
      continuousAt_const.congr_of_eventuallyEq hLocal
    exact hAt.continuousWithinAt
  exact hBall.constant hC hCenter hq

/-- The bound on the finite shifted grid controls every degree outside the tube.
The selected grid point inherits both avoidance properties from the observation ball. -/
theorem meshPolygon_abs_index_le_of_grid_angle_bounds {n : ℕ} (hn : 0 < n)
    (z : Vertices n) (hZ : ∀ i, ‖z i‖ ≤ (n : ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hGrid : ∀ j ∈ meshGrid n, |meshPolygonPrincipalAngleSum z (meshGridPoint n j)| ≤ B)
    {y : ℂ} (hy : y ∉ polygonTube z) :
    |(chordClosedIndex (meshPolygon z) y : ℝ)| ≤ (B + Real.pi) / (2 * Real.pi) := by
  have hT : 0 < meshSize n := meshSize_pos hn
  by_cases hRange : ‖y‖ ≤ (n : ℝ)
  · obtain ⟨j, hj, hd⟩ := exists_meshGridPoint_dist_le hn
      ((Complex.abs_re_le_norm y).trans hRange) ((Complex.abs_im_le_norm y).trans hRange)
    let q := meshGridPoint n j
    have hRadius : 0 ≤ tubeRadius n := by unfold tubeRadius; positivity
    have hq : q ∈ Metric.closedBall y (tubeRadius n) := by
      apply Metric.mem_closedBall.2
      rw [dist_comm q y]
      exact hd.trans (by linarith only [hRadius])
    have hAvoid := closedBall_avoids_polygon_of_notMem_polygonTube z hy hq
    rw [meshPolygon_index_eq_of_mem_closedBall z hy hq]
    exact meshPolygon_abs_index_le_of_principalAngleSum_le hT z q hAvoid.1 (hGrid j hj)
  · have hSmall := norm_meshPolygon_le_of_vertices hT z hZ
    have hZero := chordClosedIndex_eq_zero_of_norm_lt (meshPolygon z) (hSmall.trans_lt (lt_of_not_ge hRange))
    rw [hZero, Int.cast_zero, abs_zero]
    exact div_nonneg (add_nonneg hB Real.pi_pos.le) (by positivity)


end BrownianWinding

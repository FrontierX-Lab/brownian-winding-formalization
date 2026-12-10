import BrownianWinding.BridgeKernel
import BrownianWinding.PolygonWindingGrid

namespace BrownianWinding

open Set

/-- Every cell segment lies on the interpolating polygon. -/
theorem meshSegment_subset_polygonTrace {n : ℕ} (z : Vertices n) (i : Fin (meshSize n)) :
    segment ℝ (z i.castSucc) (z i.succ) ⊆ pathTrace (meshPolygon z) := by
  rintro y ⟨a, b, ha, hb, hab, hpoint⟩
  let t : unitInterval := ⟨b, ⟨hb, by linarith⟩⟩
  refine ⟨meshCellParameter i t, ?_⟩
  rw [meshPolygon_meshCellParameter]
  change (1 - b) • z i.castSucc + b • z i.succ = y
  rw [show 1 - b = a by linarith]
  exact hpoint

/-- The principal angle reverses sign when the edge misses the observation point. -/
theorem principalArg_reverse_of_not_mem_segment {x z y : ℂ} (hy : y ∉ segment ℝ x z) :
    Complex.arg ((x - y) / (z - y)) = -Complex.arg ((z - y) / (x - y)) := by
  have hPhi : Complex.arg ((z - y) / (x - y)) ≠ Real.pi := (bridgePhi_mem_Ioo hy).2.ne
  rw [← inv_div, Complex.arg_inv, if_neg hPhi]

/-- The grid angle estimates are needed only at grid points outside the polygon trace. -/
theorem meshPolygon_abs_index_le_of_grid_angle_bounds_off_trace {n : ℕ} (hn : 0 < n)
    (z : Vertices n) (hZ : ∀ i, ‖z i‖ ≤ (n : ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hGrid : ∀ j ∈ meshGrid n, meshGridPoint n j ∉ pathTrace (meshPolygon z) →
      |meshPolygonPrincipalAngleSum z (meshGridPoint n j)| ≤ B)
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
    exact meshPolygon_abs_index_le_of_principalAngleSum_le hT z q hAvoid.1 (hGrid j hj hAvoid.1)
  · have hSmall := norm_meshPolygon_le_of_vertices hT z hZ
    have hZero := chordClosedIndex_eq_zero_of_norm_lt (meshPolygon z) (hSmall.trans_lt (lt_of_not_ge hRange))
    rw [hZero, Int.cast_zero, abs_zero]
    exact div_nonneg (add_nonneg hB Real.pi_pos.le) (by positivity)

end BrownianWinding

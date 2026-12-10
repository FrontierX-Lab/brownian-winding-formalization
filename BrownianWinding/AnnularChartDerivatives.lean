import BrownianWinding.AffineSegmentDerivative
import BrownianWinding.LiftedBackwardChartSmooth
import Mathlib.Tactic.Linarith

namespace BrownianWinding

open Set

/-- The compact chart parameters needed by the stopped process. -/
def annularGridTaylorBox (T ε M : ℝ) : Set (ℝ × ℂ × ℂ) :=
  Icc (0 : ℝ) T ×ˢ ((Metric.closedBall (0 : ℂ) M ∩ {z : ℂ | ε ≤ ‖z‖}) ×ˢ
    Metric.closedBall (0 : ℂ) (ε / 2))

theorem isCompact_annularGridTaylorBox (T ε M : ℝ) : IsCompact (annularGridTaylorBox T ε M) :=
  isCompact_Icc.prod (((isCompact_closedBall (0 : ℂ) M).inter_right
    (isClosed_le continuous_const continuous_norm)).prod (isCompact_closedBall _ _))

theorem annularGridTaylorBox_subset_centeredChart {q T ε M : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) :
    annularGridTaylorBox T ε M ⊆
      {p : ℝ × ℂ × ℂ | 0 < laplaceDenom q T p.1 ∧ ‖p.2.2‖ < ‖p.2.1‖} := by
  rintro ⟨t, z, d⟩ ⟨ht, ⟨⟨_, hz⟩, hd⟩⟩
  have hA : 0 ≤ 2 * q * (T - t) := mul_nonneg (by positivity) (sub_nonneg.2 ht.2)
  have hd' : ‖d‖ ≤ ε / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hd
  exact ⟨by unfold laplaceDenom; linarith only [hA],
    (hd'.trans_lt (half_lt_self hε)).trans_le hz⟩

private theorem annularGridTaylorBox_space_segment {T ε M t : ℝ} (ht : t ∈ Icc 0 T)
    {z d : ℂ} (hz : ε ≤ ‖z‖) (hZM : ‖z‖ ≤ M) (hd : ‖d‖ ≤ ε / 2) :
    ∀ u ∈ Icc (0 : ℝ) 1, (t, z, 0) + u • (0, 0, d) ∈ annularGridTaylorBox T ε M := by
  intro u hu
  have hNorm : ‖u • d‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans hd
  have hPoint : ((t, z, 0) : ℝ × ℂ × ℂ) + u • (0, 0, d) = (t, z, u • d) := by simp
  rw [hPoint]
  exact ⟨ht, ⟨⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hZM, hz⟩,
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hNorm⟩⟩

private theorem annularGridTaylorBox_time_segment {T ε M t v : ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ v)
    (ht0 : 0 ≤ t - v) (htT : t ≤ T) {z : ℂ} (hz : ε ≤ ‖z‖) (hZM : ‖z‖ ≤ M) :
    ∀ u ∈ Icc (0 : ℝ) 1, (t, z, 0) + u • (-v, 0, 0) ∈ annularGridTaylorBox T ε M := by
  intro u hu
  have hLow := mul_nonneg hu.1 hv
  have hHigh := mul_le_mul_of_nonneg_right hu.2 hv
  have hTime : t - u * v ∈ Icc 0 T := ⟨by linarith only [ht0, hHigh], by linarith only [htT, hLow]⟩
  have hPoint : ((t, z, 0) : ℝ × ℂ × ℂ) + u • (-v, 0, 0) = (t - u * v, z, 0) := by
    simp [smul_eq_mul, sub_eq_add_neg]
  rw [hPoint]
  exact ⟨hTime, ⟨⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hZM, hz⟩,
    Metric.mem_closedBall_self (by positivity)⟩⟩

/-- The spatial chord chart has uniformly bounded iterated derivatives
after the natural factor `‖d‖^m` for the chord length. -/
theorem exists_uniform_centeredChart_spatial_derivative (ξ : ℝ) {q T ε M : ℝ}
    (hq : 0 ≤ q) (hε : 0 < ε) (m : ℕ) :
    ∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ z d : ℂ, ε ≤ ‖z‖ → ‖z‖ ≤ M → ‖d‖ ≤ ε / 2 →
      let g := fun u : ℝ => centeredLiftedBackwardLaplaceChart ξ q T (t, z, u • d)
      ContDiffOn ℝ m g (Icc 0 1) ∧ ∀ u ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin m g (Icc 0 1) u‖ ≤ C * ‖d‖ ^ m := by
  obtain ⟨C, hC, hBound⟩ := exists_uniform_affineSegment_derivative_bound
    (isOpen_centeredLiftedBackwardLaplaceChart q T) (isCompact_annularGridTaylorBox T ε M)
    (annularGridTaylorBox_subset_centeredChart hq hε) m
    (contDiffOn_centeredLiftedBackwardLaplaceChart ξ q T m)
  refine ⟨C, hC, ?_⟩
  intro t ht z d hz hZM hd
  have H := hBound (t, z, 0) (0, 0, d) (annularGridTaylorBox_space_segment ht hz hZM hd)
  simpa using H

/-- The time expansion goes backward from the right endpoint along the chart
at zero displacement. Its derivative carries the natural step factor `v^m`. -/
theorem exists_uniform_centeredChart_backwardTime_derivative (ξ : ℝ) {q T ε M : ℝ}
    (hq : 0 ≤ q) (hε : 0 < ε) (m : ℕ) :
    ∃ C ≥ 0, ∀ t v : ℝ, 0 ≤ v → 0 ≤ t - v → t ≤ T →
      ∀ z : ℂ, ε ≤ ‖z‖ → ‖z‖ ≤ M →
      let g := fun u : ℝ => centeredLiftedBackwardLaplaceChart ξ q T (t - u * v, z, 0)
      ContDiffOn ℝ m g (Icc 0 1) ∧ ∀ u ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin m g (Icc 0 1) u‖ ≤ C * v ^ m := by
  obtain ⟨C, hC, hBound⟩ := exists_uniform_affineSegment_derivative_bound
    (isOpen_centeredLiftedBackwardLaplaceChart q T) (isCompact_annularGridTaylorBox T ε M)
    (annularGridTaylorBox_subset_centeredChart hq hε) m
    (contDiffOn_centeredLiftedBackwardLaplaceChart ξ q T m)
  refine ⟨C, hC, ?_⟩
  intro t v hv ht₀ htT z hz hZM
  have H := hBound (t, z, 0) (-v, 0, 0) (annularGridTaylorBox_time_segment hε.le hv ht₀ htT hz hZM)
  simpa [Real.norm_of_nonneg hv, max_eq_left hv, smul_eq_mul, sub_eq_add_neg] using H

#print axioms exists_uniform_centeredChart_spatial_derivative
#print axioms exists_uniform_centeredChart_backwardTime_derivative

end BrownianWinding

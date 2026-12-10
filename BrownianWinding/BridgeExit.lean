import BrownianWinding.MeshCore
import Mathlib.Tactic.Abel

namespace BrownianWinding

open MeasureTheory Set

/-- A deterministic bound for the normalized bridge obtained from a Wiener
sample. The interpolation error and centered Gaussian residual are kept
separate. -/
theorem bridgePath_dist_le (h : ℝ) (x z : ℂ) (w : PlanarPath) (t : unitInterval) :
    dist (bridgePath h x z w t) x ≤ ‖z - x‖ + Real.sqrt h * (2 * ‖w‖) := by
  have ht₀ : 0 ≤ (t : ℝ) := t.prop.1
  have ht₁ : (t : ℝ) ≤ 1 := t.prop.2
  have hr := Real.sqrt_nonneg h
  have hpath : (bridgePath h x z w t) - x =
      (t : ℝ) • (z - x) + Real.sqrt h • (w t - (t : ℝ) • w 1) := by
    simp only [bridgePath, ContinuousMap.coe_mk, sub_smul, one_smul, smul_sub]
    abel
  have hChord : ‖(t : ℝ) • (z - x)‖ ≤ ‖z - x‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht₀]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₁
  have hCentered : ‖w t - (t : ℝ) • w 1‖ ≤ 2 * ‖w‖ := by
    have hn := norm_sub_le (w t) ((t : ℝ) • w 1)
    rw [norm_smul, Real.norm_of_nonneg ht₀] at hn
    have ht := w.norm_coe_le_norm t
    have h1 := w.norm_coe_le_norm 1
    have hsmul := mul_le_of_le_one_left (norm_nonneg (w 1)) ht₁
    linarith
  rw [dist_eq_norm, hpath]
  refine (norm_add_le _ _).trans (add_le_add hChord ?_)
  rw [norm_smul, Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left hCentered hr

/-- If the endpoint increment stays below half the confinement radius, the
exit event pulls back into a large sup-norm event for the original Wiener
sample, with threshold R/4. -/
theorem bridgeExit_le_wienerSup (μ : Measure PlanarPath) {h R : ℝ}
    (hh : 0 < h) (x z : ℂ) (hinc : ‖z - x‖ ≤ R * Real.sqrt h / 2) :
    bridgeLaw μ h x z (staysIn (Metric.ball x (R * Real.sqrt h)))ᶜ ≤
      μ {w | R / 4 ≤ ‖w‖} := by
  have hBall := measurableSet_staysIn_ball x (R * Real.sqrt h)
  rw [bridgeLaw, Measure.map_apply (measurable_bridgePath h x z) hBall.compl]
  apply measure_mono
  intro w hw
  by_contra hn
  have hnorm : ‖w‖ < R / 4 := lt_of_not_ge hn
  apply hw
  intro t
  apply Metric.mem_ball.mpr
  have hlt := mul_lt_mul_of_pos_left (show 2 * ‖w‖ < R / 2 by linarith) (Real.sqrt_pos.2 hh)
  exact (bridgePath_dist_le h x z w t).trans_lt (by nlinarith)

end BrownianWinding

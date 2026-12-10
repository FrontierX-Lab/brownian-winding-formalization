import BrownianWinding.GaussianTailMoments
import BrownianWinding.MeshBridgeExit

namespace BrownianWinding

open MeasureTheory
open scoped ENNReal

/-- The actual continuous-path Wiener law has every positive finite Lp moment
for the uniform path norm. -/
theorem wiener_path_memLp (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {p : ℝ} (hp : 0 < p) : MemLp id (ENNReal.ofReal p) μ := by
  apply memLp_of_norm_gaussian_tail (μ := μ) (f := id) measurable_id.aestronglyMeasurable
    (C := 4) (b := 1 / 8) (by norm_num) (by norm_num) _ hp
  intro a ha
  simpa only [id_eq, show -(1 / 8 : ℝ) * a ^ 2 = -a ^ 2 / 8 by ring] using
    wiener_sup_tail μ hμ ha

theorem wiener_sup_memLp (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {p : ℝ} (hp : 0 < p) : MemLp (fun w : PlanarPath => ‖w‖) (ENNReal.ofReal p) μ :=
  (wiener_path_memLp μ hμ hp).norm

/-- The unit bridge has the same moment finiteness by its deterministic bound
by twice the uniform norm of the original Wiener path. -/
theorem unitBridge_path_memLp (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {p : ℝ} (hp : 0 < p) : MemLp id (ENNReal.ofReal p) (bridgeLaw μ 1 0 0) := by
  have hB := measurable_bridgePath 1 0 0
  have hMem : MemLp (bridgePath 1 0 0) (ENNReal.ofReal p) μ := by
    have hW := (wiener_sup_memLp μ hμ hp).const_mul 2
    apply hW.mono' hB.aestronglyMeasurable
    refine ae_of_all μ fun w => (ContinuousMap.norm_le (bridgePath 1 0 0 w) (by positivity)).2 ?_
    intro t
    simpa using bridgePath_dist_le 1 (0 : ℂ) 0 w t
  unfold bridgeLaw
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hB.aemeasurable).2 hMem

theorem unitBridge_sup_memLp (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {p : ℝ} (hp : 0 < p) :
    MemLp (fun w : PlanarPath => ‖w‖) (ENNReal.ofReal p) (bridgeLaw μ 1 0 0) :=
  (unitBridge_path_memLp μ hμ hp).norm

#print axioms wiener_path_memLp
#print axioms wiener_sup_memLp
#print axioms unitBridge_path_memLp
#print axioms unitBridge_sup_memLp

end BrownianWinding

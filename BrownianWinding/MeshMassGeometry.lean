import BrownianWinding.BridgeEstimates
import BrownianWinding.GeometryCore
import BrownianWinding.MeshSizes
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal Pointwise

/-- The closed tube is a compact Minkowski sum. -/
theorem isCompact_polygonTube {n : ℕ} (z : Vertices n) : IsCompact (polygonTube z) := by
  let w := meshPolygon z
  let A := pathTrace w ∪ closingChord w
  let B := Metric.closedBall (0 : ℂ) (tubeRadius n)
  have hTrace : IsCompact (pathTrace w) := isCompact_range w.continuous
  have hSegment : IsCompact (closingChord w) := by
    unfold closingChord
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hEq : polygonTube z = A + B := by
    ext y
    constructor
    · rintro ⟨u, hu, hdist⟩
      exact ⟨u, hu, y - u, by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hdist,
        by abel⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      refine ⟨u, hu, ?_⟩
      simpa [B, Metric.mem_closedBall, dist_eq_norm] using hv
  rw [hEq]
  exact (hTrace.union hSegment).add hB

theorem measurableSet_polygonTube {n : ℕ} (z : Vertices n) : MeasurableSet (polygonTube z) :=
  (isCompact_polygonTube z).isClosed.measurableSet

theorem volume_polygonTube_ne_top {n : ℕ} (z : Vertices n) :
    (volume : Measure ℂ) (polygonTube z) ≠ ∞ :=
  (isCompact_polygonTube z).measure_ne_top

private theorem overlapCount_eq_sum_indicator {n : ℕ} (κ : ℝ) (z : Vertices n) (y : ℂ) :
    (overlapCount κ z y : ℝ) =
      ∑ i : Fin (meshSize n), (confinementDisk κ z i).indicator (fun _ => (1 : ℝ)) y := by
  classical
  unfold overlapCount
  have hCount :
      (((Finset.univ : Finset (Fin (meshSize n))).filter
        (fun i => y ∈ confinementDisk κ z i)).card : ℝ) =
      ∑ i ∈ (Finset.univ : Finset (Fin (meshSize n))).filter
        (fun i => y ∈ confinementDisk κ z i), (1 : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  simp only [hCount, Finset.sum_filter, Set.indicator]

/-- The integrated overlap count is the sum of the disk areas. -/
theorem integral_overlapCount {n : ℕ} (hn : 0 < n) (κ : ℝ) (z : Vertices n) :
    Integrable (fun y => (overlapCount κ z y : ℝ)) ∧
      (∫ y, (overlapCount κ z y : ℝ)) = Real.pi * meshRange κ n ^ 2 := by
  let f (i : Fin (meshSize n)) := (confinementDisk κ z i).indicator (fun _ => (1 : ℝ))
  have hMeas (i : Fin (meshSize n)) : MeasurableSet (confinementDisk κ z i) :=
    Metric.isOpen_ball.measurableSet
  have hInt (i : Fin (meshSize n)) : Integrable (f i) := by
    apply (integrable_indicator_iff (hMeas i)).2
    exact integrableOn_const (by
      unfold confinementDisk
      rw [Complex.volume_ball]
      finiteness)
  have hShift : (fun y => (overlapCount κ z y : ℝ)) =
      (fun y => ∑ i : Fin (meshSize n), f i y) := by
    funext y
    exact overlapCount_eq_sum_indicator κ z y
  have hρ : 0 ≤ meshRadius κ n :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hρ₂ : meshRadius κ n ^ 2 = meshRange κ n ^ 2 * meshStep n := by
    unfold meshRadius
    have hSize : 0 ≤ (meshSize n : ℝ) := Nat.cast_nonneg _
    rw [mul_pow, Real.sq_sqrt (by unfold meshStep; exact div_nonneg zero_le_one hSize)]
  rw [hShift]
  refine ⟨integrable_finsetSum _ (fun i _ => hInt i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  calc
    _ = ∑ _i : Fin (meshSize n), Real.pi * meshRadius κ n ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show f i = (confinementDisk κ z i).indicator (fun _ => (1 : ℝ)) by rfl,
        integral_indicator_const (1 : ℝ) (hMeas i), smul_eq_mul, mul_one]
      change (volume (Metric.ball (z i.castSucc) (meshRadius κ n))).toReal = _
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ]
      simp [mul_comm]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hρ₂]
      rw [show (meshSize n : ℝ) * (Real.pi * (meshRange κ n ^ 2 * meshStep n)) =
        Real.pi * meshRange κ n ^ 2 * (meshStep n * (meshSize n : ℝ)) by ring,
        meshStep_mul_size hn, mul_one]

/-- The active coefficient is integrable, with total mass at most the full bridge mass. -/
theorem integral_activeCoefficient_le {n : ℕ} (hn : 0 < n) (κ : ℝ) (z : Vertices n) :
    Integrable (activeCoefficient κ z) ∧
      (∫ y, activeCoefficient κ z y) ≤ 1 / (2 * Real.pi) := by
  classical
  let c (i : Fin (meshSize n)) := bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ)
  let g (i : Fin (meshSize n)) := (confinementDisk κ z i).indicator (c i)
  have hSize : 0 < (meshSize n : ℝ) := by exact_mod_cast meshSize_pos hn
  have hstep : 0 < meshStep n := div_pos one_pos hSize
  have hc (i : Fin (meshSize n)) : Integrable (c i) :=
    integrable_bridgeCoefficient hstep _ _
  have hg (i : Fin (meshSize n)) : Integrable (g i) :=
    (hc i).indicator Metric.isOpen_ball.measurableSet
  have he : activeCoefficient κ z = (fun y => ∑ i : Fin (meshSize n), g i y) := by
    funext y
    simp only [activeCoefficient, g, c, Set.indicator]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hg i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hg i)]
  calc
    _ ≤ ∑ i : Fin (meshSize n), ∫ y, c i y := by
      apply Finset.sum_le_sum
      intro i _
      exact integral_mono (hg i) (hc i) (fun y =>
        Set.indicator_le_self' (fun _ _ => bridgeCoefficient_nonneg _ _ _ _) y)
    _ = ∑ _i : Fin (meshSize n), meshStep n / (2 * Real.pi) :=
      Finset.sum_congr rfl (fun _ _ => integral_bridgeCoefficient hstep _ _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_div_assoc, mul_comm (meshSize n : ℝ), meshStep_mul_size hn]

end BrownianWinding

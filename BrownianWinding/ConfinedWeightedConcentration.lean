import BrownianWinding.RadiusBound
import BrownianWinding.ConfinedBoundedDifference
import BrownianWinding.ConfinedProductConcentration
import Mathlib.MeasureTheory.Integral.Prod

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

private theorem volume_sector_ne_top (w : PlanarPath) (c : Convention) (k : ℤ) (hk : 2 ≤ k.natAbs) :
    (volume : Measure ℂ) (sector c w k) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (measure_mono (highSector_subset_radiusBall w c k hk))
  rw [Complex.volume_closedBall]
  finiteness

theorem measurable_sectorMeasureIntegral (c : Convention) (k : ℤ)
    (f : ℂ → ℝ) (hf : Measurable f) :
    Measurable (fun w : PlanarPath => ∫ y, f y ∂sectorMeasure c w k) := by
  let S := {p : PlanarPath × ℂ | p.2 ∈ sector c p.1 k}
  have hS : MeasurableSet S := measurableSet_sector_joint c k
  have hIntegrand : Measurable (fun p : PlanarPath × ℂ => (sector c p.1 k).indicator f p.2) :=
    show Measurable (S.indicator (f ∘ Prod.snd)) from (hf.comp measurable_snd).indicator hS
  have hInt : Measurable (fun w : PlanarPath => ∫ y, (sector c w k).indicator f y) :=
    hIntegrand.stronglyMeasurable.integral_prod_right'.measurable
  have hScale : 0 ≤ 2 * Real.pi * (k : ℝ) ^ 2 := by positivity
  have hEq (w : PlanarPath) :
      (∫ y, f y ∂sectorMeasure c w k) =
        (2 * Real.pi * (k : ℝ) ^ 2) * ∫ y, (sector c w k).indicator f y := by
    have hSector : MeasurableSet (sector c w k) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    rw [sectorMeasure, integral_smul_measure, ENNReal.toReal_ofReal hScale, smul_eq_mul,
      integral_indicator hSector]
  simp only [hEq]
  exact measurable_const.mul hInt

private theorem abs_sectorMeasureIntegral_le (w : PlanarPath) (c : Convention) (k : ℤ)
    (hk : 2 ≤ k.natAbs) (f : ℂ → ℝ) {M : ℝ} (hBound : ∀ y, |f y| ≤ M) :
    |∫ y, f y ∂sectorMeasure c w k| ≤
      (2 * Real.pi * (k : ℝ) ^ 2) * (M * sectorArea c w k) := by
  have hScale : 0 ≤ 2 * Real.pi * (k : ℝ) ^ 2 := by positivity
  have hInt : |∫ y in sector c w k, f y| ≤ M * sectorArea c w k := by
    simpa only [Real.norm_eq_abs, Measure.real, sectorArea] using
      norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f) (volume_sector_ne_top w c k hk).lt_top
        (fun y _ => by simpa only [Real.norm_eq_abs] using hBound y)
  rw [sectorMeasure, integral_smul_measure, ENNReal.toReal_ofReal hScale, smul_eq_mul,
    abs_mul, abs_of_nonneg hScale]
  exact mul_le_mul_of_nonneg_left hInt hScale

/-- The bounded spatial test in §8 concentrates under the confined product law. -/
theorem confinedWeightedConcentration {k : ℤ} (hk : 3 ≤ k.natAbs)
    (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) {κ B : ℝ} (hκ : 0 < κ)
    (z : Vertices k.natAbs) (hz : GoodMesh κ B z) (c : Convention)
    (f : ℂ → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0 < M) (hBound : ∀ y, |f y| ≤ M)
    (a : ℝ) (ha : 0 ≤ a) :
    let P := confinedProductLaw μ κ z
    let F := fun w => ∫ y, f y ∂sectorMeasure c (glueMesh z w) k
    P {w | a < |F w - ∫ u, F u ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-(a ^ 2 * meshSize k.natAbs) /
        (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * M ^ 2 * (meshRange κ k.natAbs) ^ 4))) := by
  let n := k.natAbs
  let R := meshRange κ n
  let ρ := meshRadius κ n
  let scale : ℝ := 2 * Real.pi * (k : ℝ) ^ 2
  let F (w : Fin (meshSize n) → PlanarPath) := ∫ y, f y ∂sectorMeasure c (glueMesh z w) k
  have hn : 0 < n := by omega
  have hk₂ : 2 ≤ k.natAbs := by omega
  have hScale : 0 ≤ scale := by dsimp [scale]; positivity
  let d : ℝ≥0 := ⟨scale * (M * (Real.pi * ρ ^ 2)),
    mul_nonneg hScale (mul_nonneg hM.le (mul_nonneg Real.pi_pos.le (sq_nonneg ρ)))⟩
  have hFM : Measurable F := (measurable_sectorMeasureIntegral c k f hf).comp (measurable_glueMesh z)
  have hFK (w : Fin (meshSize n) → PlanarPath) (hw : ∀ i, w i ∈ confinedBridgePaths κ z i) :
      |F w| ≤ scale * (M * (Real.pi * (R + ρ) ^ 2)) := by
    refine (abs_sectorMeasureIntegral_le (glueMesh z w) c k hk₂ f hBound).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM.le) hScale
    refine (sectorArea_le_radius (glueMesh z w) c k hk₂).2.trans ?_
    have hNonneg : 0 ≤ pathRadius (glueMesh z w) := by
      change 0 ≤ ⨆ t, ‖glueMesh z w t‖
      rw [← ContinuousMap.norm_eq_iSup_norm]
      exact norm_nonneg _
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hNonneg (pathRadius_glueMesh_le_range_add_radius hn hz w hw) 2) Real.pi_pos.le
  have hOsc (i : Fin (meshSize n)) (u v : Fin (meshSize n) → PlanarPath)
      (hu : ∀ j, u j ∈ confinedBridgePaths κ z j) (hv : ∀ j, v j ∈ confinedBridgePaths κ z j)
      (hSame : ∀ j, j ≠ i → u j = v j) : |F u - F v| ≤ (d : ℝ) :=
    sectorMeasureIntegral_glueMesh_bounded_difference z u v i hSame
      (fun j => (hu j).1) (fun j => (hv j).1) (hu i).2 (hv i).2 c k hk₂ f hf hM.le hBound
  have hT : (meshSize n : ℝ) ≠ 0 := by exact_mod_cast (meshSize_pos hn).ne'
  have hR : 0 < R := by
    have hN : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact Real.sqrt_pos.2 (mul_pos hκ (Real.log_pos hN))
  have hρ : ρ ^ 2 = R ^ 2 / (meshSize n : ℝ) := by
    unfold ρ meshRadius
    rw [mul_pow, Real.sq_sqrt (by unfold meshStep; positivity), meshStep, mul_one_div]
  have hDenom : (∑ _i : Fin (meshSize n), (d : ℝ)^2) =
      4 * Real.pi ^ 4 * (k : ℝ) ^ 4 * M ^ 2 * R ^ 4 / (meshSize n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (meshSize n : ℝ) * (scale * (M * (Real.pi * ρ ^ 2))) ^ 2 = _
    rw [hρ]
    dsimp only [scale]
    field_simp [hT] <;> ring
  have hExp : -(2 * a ^ 2) / (∑ _i : Fin (meshSize n), (d : ℝ)^2) =
      -(a ^ 2 * meshSize n) / (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * M ^ 2 * R ^ 4) := by
    have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by rintro rfl; omega)
    rw [hDenom, div_div_eq_mul_div]
    field_simp [hT, hk₀, hR.ne', Real.pi_ne_zero, hM.ne'] <;> ring
  have h := confinedProduct_boundedDifferences μ hμ κ z F hFM _ hFK (fun _ => d) hOsc a ha
  rw [hExp] at h
  exact h

#print axioms confinedWeightedConcentration

end BrownianWinding

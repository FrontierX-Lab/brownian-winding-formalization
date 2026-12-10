import BrownianWinding.ConfinedMeanRates
import BrownianWinding.ConfinedProductConcentration
import BrownianWinding.PathContinuity
import BrownianWinding.RadiusBound

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- The normalized product law is supported on the prescribed bridge paths. -/
theorem ae_confinedProductLaw_mem_bridgePaths (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) {n : ℕ} (κ : ℝ) (z : Vertices n)
    (hPos : ∀ i : Fin (meshSize n),
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0) :
    ∀ᵐ w ∂confinedProductLaw μ κ z, ∀ i, w i ∈ confinedBridgePaths κ z i := by
  let ν (i : Fin (meshSize n)) := confinedBridgeLaw μ κ z i
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => probability_confinedBridgeLaw μ hμ κ z i (hPos i)
  change ∀ᵐ w ∂Measure.pi ν, ∀ i, w i ∈ confinedBridgePaths κ z i
  rw [ae_all_iff]
  intro i
  apply (measurePreserving_eval ν i).quasiMeasurePreserving.ae
  exact Filter.Eventually.and
    ((confinedBridgeLaw_absolutelyContinuous μ κ z i).ae_le (ae_meshBridgeLaw_endpoints μ hμ z i))
    ((confinedBridgeLaw_absolutelyContinuous_restrict μ κ z i).ae_le
      (ae_restrict_mem (measurableSet_staysIn_ball _ _)))

/-- The confined mean is bounded by the area of the deterministic radius ball. -/
theorem confinedAreaMean_le_range_ball (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {k : ℤ} (hk : 3 ≤ k.natAbs) {κ B : ℝ} (hκ : 0 ≤ κ)
    {z : Vertices k.natAbs} (hz : GoodMesh κ B z)
    (hPos : ∀ i : Fin (meshSize k.natAbs),
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0) (c : Convention) :
    0 ≤ confinedAreaMean μ κ z c k ∧
      confinedAreaMean μ κ z c k ≤ 4 * Real.pi * κ * Real.log k.natAbs := by
  let n := k.natAbs
  let ν (i : Fin (meshSize n)) := confinedBridgeLaw μ κ z i
  let P := Measure.pi ν
  let R := meshRange κ n
  let ρ := meshRadius κ n
  let J := Real.pi * (R + ρ) ^ 2
  let f (w : Fin (meshSize n) → PlanarPath) := sectorArea c (glueMesh z w) k
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => probability_confinedBridgeLaw μ hμ κ z i (hPos i)
  have hn : 0 < n := by omega
  have hk₂ : 2 ≤ k.natAbs := by omega
  have hSupp : ∀ᵐ w ∂P, ∀ i, w i ∈ confinedBridgePaths κ z i :=
    ae_confinedProductLaw_mem_bridgePaths μ hμ κ z hPos
  have hMeas : Measurable f := (measurable_sectorArea c k).comp (measurable_glueMesh z)
  have hf₀ (w) : 0 ≤ f w := (sectorArea_le_radius (glueMesh z w) c k hk₂).1
  have hBound : f ≤ᵐ[P] (fun _ => J) := by
    filter_upwards [hSupp] with w hw
    refine (sectorArea_le_radius (glueMesh z w) c k hk₂).2.trans ?_
    have hNonneg : 0 ≤ pathRadius (glueMesh z w) := by
      rw [show pathRadius (glueMesh z w) = ‖glueMesh z w‖ from
        (ContinuousMap.norm_eq_iSup_norm (glueMesh z w)).symm]
      exact norm_nonneg _
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hNonneg (pathRadius_glueMesh_le_range_add_radius hn hz w hw) 2) Real.pi_pos.le
  have hConst : Integrable (fun _ : (Fin (meshSize n) → PlanarPath) => J) P := integrable_const _
  have hf : Integrable f P := hConst.mono' hMeas.aestronglyMeasurable (by
    filter_upwards [hBound] with w hw
    simpa only [Real.norm_of_nonneg (hf₀ w)] using hw)
  have hInt : (∫ w, f w ∂P) ≤ J :=
    (integral_mono_ae hf hConst hBound).trans_eq (by simp)
  have hT : (1 : ℝ) ≤ meshSize n := by
    exact_mod_cast (show 1 ≤ meshSize n from meshSize_pos hn)
  have hStep : meshStep n ≤ 1 := by
    unfold meshStep
    exact (div_le_one (by linarith : 0 < (meshSize n : ℝ))).2 hT
  have hRadius : ρ ≤ R := by
    have hSqrt : Real.sqrt (meshStep n) ≤ 1 := (Real.sqrt_le_sqrt hStep).trans_eq Real.sqrt_one
    change R * Real.sqrt (meshStep n) ≤ R
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hSqrt
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hρ : 0 ≤ ρ := by dsimp [ρ, meshRadius]; positivity
  have hR2 : R ^ 2 = κ * Real.log n := by
    exact Real.sq_sqrt (mul_nonneg hκ (by linarith only [log_three_le_nat_log hk]))
  change 0 ≤ (∫ w, f w ∂P) ∧ (∫ w, f w ∂P) ≤ _
  refine ⟨integral_nonneg hf₀, hInt.trans ?_⟩
  calc
    J ≤ Real.pi * (2 * R) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      exact pow_le_pow_left₀ (add_nonneg hR hρ) (by linarith only [hRadius]) 2
    _ = 4 * Real.pi * (R ^ 2) := by ring
    _ = _ := by rw [hR2]; ring

end BrownianWinding

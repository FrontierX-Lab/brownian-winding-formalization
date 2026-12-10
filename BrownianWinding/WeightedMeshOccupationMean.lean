import BrownianWinding.BridgeOccupationSigned
import BrownianWinding.WeightedBridgeOccupation
import BrownianWinding.MeshOccupationApproximation
import BrownianWinding.MeshSizes
import BrownianWinding.WeightedDensityError

namespace BrownianWinding

open scoped BoundedContinuousFunction

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-- Expected unit-time occupation test under the original short-bridge laws at
a deterministic mesh. The short-bridge occupations use physical duration. -/
noncomputable def meshExpectedOccupation {n : ℕ} (μ : Measure PlanarPath)
    (z : Vertices n) (f : ℂ →ᵇ ℝ) : ℝ :=
  ∑ i : Fin (meshSize n),
    ∫ w, (∫ y, f y ∂occupationMeasure (meshStep n) w) ∂meshBridgeLaw μ z i

/-- Sum of all leading coefficients before either confinement restriction. -/
noncomputable def fullMeshCoefficient {n : ℕ} (z : Vertices n) (y : ℂ) : ℝ :=
  ∑ i : Fin (meshSize n), bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y

theorem integrable_fullMeshCoefficient {n : ℕ} (hn : 0 < n) (z : Vertices n) :
    Integrable (fullMeshCoefficient z) := by
  have ht : 0 < meshStep n := div_pos one_pos
    (by exact_mod_cast meshSize_pos hn)
  exact integrable_finsetSum _ (fun i _ => integrable_bridgeCoefficient ht _ _)

theorem meshExpectedOccupation_eq_fullMeshCoefficient (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) {n : ℕ} (hn : 0 < n) (z : Vertices n) (f : ℂ →ᵇ ℝ) :
    meshExpectedOccupation μ z f = 2 * Real.pi * ∫ y : ℂ, f y * fullMeshCoefficient z y := by
  have ht : 0 < meshStep n := div_pos one_pos
    (by exact_mod_cast meshSize_pos hn)
  let a (i : Fin (meshSize n)) (y : ℂ) := bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y
  have ha (i : Fin (meshSize n)) : Integrable (fun y => f y * a i y) :=
    integrable_mul_bounded_left (integrable_bridgeCoefficient ht _ _) f.continuous.measurable
      (fun y => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y)
  have hOne (i : Fin (meshSize n)) :
      (∫ w, (∫ y, f y ∂occupationMeasure (meshStep n) w) ∂meshBridgeLaw μ z i) =
        2 * Real.pi * ∫ y : ℂ, f y * a i y :=
    bridge_expected_occupation_coefficient_real hμ ht _ _ f
  unfold meshExpectedOccupation
  simp_rw [hOne]
  rw [← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum _ (fun i _ => ha i)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (∑ i, f y * a i y) = f y * fullMeshCoefficient z y
  rw [fullMeshCoefficient, Finset.mul_sum]

/-- The loss from replacing each original conditional bridge by its left
vertex is at most Lip(f) times the disk radius plus twice the sup norm
times the common bridge-exit bound. -/
theorem meshExpectedOccupation_close_to_meshOccupationSum (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) {n : ℕ} (hn : 0 < n) (κ : ℝ) (z : Vertices n)
    (f : ℂ →ᵇ ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) {η : ℝ} (hη : 0 ≤ η)
    (hExit : ∀ i : Fin (meshSize n),
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η) :
    |meshExpectedOccupation μ z f - meshOccupationSum f z| ≤
      (L : ℝ) * meshRadius κ n + 2 * ‖f‖ * η := by
  let h := meshStep n
  let ρ := meshRadius κ n
  let G (i : Fin (meshSize n)) :=
    ∫ w, (∫ y, f y ∂occupationMeasure h w) ∂meshBridgeLaw μ z i
  have hh : 0 ≤ h := by dsimp [h, meshStep]; positivity
  have hρ : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hCell (i : Fin (meshSize n)) :
      |G i - h * f (z i.castSucc)| ≤ h * ((L : ℝ) * ρ + 2 * ‖f‖ * η) := by
    have hδ := bridge_occupation_integral_mean_close hμ hh hρ (z i.castSucc) (z i.succ) f hL
    have hExit' : (meshBridgeLaw μ z i).real (staysIn (confinementDisk κ z i))ᶜ ≤ η := by
      change (meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ).toReal ≤ η
      rw [← ENNReal.toReal_ofReal hη]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hExit i)
    change |G i - h * f (z i.castSucc)| ≤
      h * ((L : ℝ) * ρ + 2 * ‖f‖ * (meshBridgeLaw μ z i).real
        (staysIn (confinementDisk κ z i))ᶜ) at hδ
    have hScale : 0 ≤ 2 * ‖f‖ := mul_nonneg (by norm_num) (norm_nonneg f)
    exact hδ.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hExit' hScale)) hh)
  change |(∑ i, G i) - h * (∑ i : Fin (meshSize n), f (z i.castSucc))| ≤
    (L : ℝ) * ρ + 2 * ‖f‖ * η
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |G i - h * f (z i.castSucc)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (meshSize n), h * ((L : ℝ) * ρ + 2 * ‖f‖ * η) :=
      Finset.sum_le_sum (fun i _ => hCell i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (meshSize n : ℝ) * (h * ((L : ℝ) * ρ + 2 * ‖f‖ * η)) =
        (meshStep n * (meshSize n : ℝ)) * ((L : ℝ) * ρ + 2 * ‖f‖ * η) by dsimp [h]; ring,
        meshStep_mul_size hn, one_mul]

end BrownianWinding

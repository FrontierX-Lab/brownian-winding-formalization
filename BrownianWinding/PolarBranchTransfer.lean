import BrownianWinding.PolarBranchCoordinates
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- The kth branch density at a planar endpoint. The polar Jacobian was
present in the lifted density and is divided out after unwrapping. -/
noncomputable def densityOnEndpointBranch (x y : ℂ) (k : ℤ)
    (w : ℝ × ℝ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  w (‖z - y‖, bridgePhi x z y + (k : ℝ) * (2 * Real.pi)) / ENNReal.ofReal ‖z - y‖

theorem measurable_densityOnEndpointBranch (x y : ℂ) (k : ℤ)
    {w : ℝ × ℝ → ℝ≥0∞} (hw : Measurable w) :
    Measurable (densityOnEndpointBranch x y k w) := by
  unfold densityOnEndpointBranch
  have hRad : Measurable (fun z : ℂ => ‖z - y‖) := (measurable_id.sub measurable_const).norm
  exact (hw.comp (hRad.prodMk ((measurable_bridgePhi_fixed x y).add measurable_const))).div
    hRad.ennreal_ofReal

/-- Integrate a whole integer sheet against an arbitrary measurable
endpoint test set, preserving the polar area factor exactly. -/
theorem lintegral_liftedBranch_eq_endpoint {x y : ℂ} (hxy : x ≠ y) (k : ℤ)
    {w : ℝ × ℝ → ℝ≥0∞} (hw : Measurable w) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ p in liftedPolarBranch k ∩ recoverLiftedEndpoint x y ⁻¹' S, w p) =
      ∫⁻ z in S, densityOnEndpointBranch x y k w z := by
  let R := recoverLiftedEndpoint x y
  let V := R ⁻¹' S
  let d := densityOnEndpointBranch x y k w
  have hV : MeasurableSet V := hS.preimage (measurable_recoverLiftedEndpoint x y)
  have hG : Measurable (S.indicator d) := (measurable_densityOnEndpointBranch x y k hw).indicator hS
  change (∫⁻ p in liftedPolarBranch k ∩ V, w p) = ∫⁻ z in S, d z
  calc
    _ = ∫⁻ p in liftedPolarBranch k, V.indicator w p := by
      rw [lintegral_indicator hV, Measure.restrict_restrict hV, inter_comm V]
    _ = ∫⁻ p in polarCoord.target, V.indicator w (p.1, p.2 + (k : ℝ) * (2 * Real.pi)) :=
      lintegral_liftedPolarBranch_shift k (V.indicator w) (hw.indicator hV)
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * S.indicator d (R p) := by
      apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      change V.indicator w (p.1, p.2 + (k : ℝ) * (2 * Real.pi)) =
        ENNReal.ofReal p.1 * S.indicator d (R p)
      have hR := recoverLiftedEndpoint_add_turn x y p.1 p.2 k
      have hp₁ : 0 < p.1 := hp.1
      obtain ⟨hRad, hArg⟩ := recoverLiftedEndpoint_chart hxy hp
      have hRadius : ENNReal.ofReal p.1 ≠ 0 := (ENNReal.ofReal_pos.mpr hp₁).ne'
      by_cases hMem : R p ∈ S
      · have hShiftMem : (p.1, p.2 + (k : ℝ) * (2 * Real.pi)) ∈ V := by
          change recoverLiftedEndpoint x y (p.1, p.2 + (k : ℝ) * (2 * Real.pi)) ∈ S
          rwa [hR]
        rw [indicator_of_mem hShiftMem, indicator_of_mem hMem]
        change w (p.1, p.2 + (k : ℝ) * (2 * Real.pi)) =
          ENNReal.ofReal p.1 * densityOnEndpointBranch x y k w (recoverLiftedEndpoint x y p)
        rw [densityOnEndpointBranch, hRad, hArg]
        exact (ENNReal.mul_div_cancel hRadius ENNReal.ofReal_ne_top).symm
      · have hShiftMem : (p.1, p.2 + (k : ℝ) * (2 * Real.pi)) ∉ V := by
          change recoverLiftedEndpoint x y (p.1, p.2 + (k : ℝ) * (2 * Real.pi)) ∉ S
          rwa [hR]
        rw [indicator_of_notMem hShiftMem, indicator_of_notMem hMem, mul_zero]
    _ = ∫⁻ z : ℂ, S.indicator d z := lintegral_recoverLiftedEndpoint hxy _ hG
    _ = _ := lintegral_indicator hS d

end BrownianWinding

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import BrownianWinding.AngularShift

namespace BrownianWinding

open MeasureTheory Complex Metric
open scoped ComplexConjugate

/-- Reflection in the real line through the endpoints `0` and `z`. -/
noncomputable def chordReflection (z : ℂ) (hz : z ≠ 0) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  Complex.conjLIE.trans (rotation ⟨z / conj z, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hz)]⟩)

theorem chordReflection_apply {z : ℂ} (hz : z ≠ 0) (y : ℂ) :
    chordReflection z hz y = (z / conj z) * conj y := by
  rfl

@[simp] theorem chordReflection_endpoint {z : ℂ} (hz : z ≠ 0) :
    chordReflection z hz z = z := by
  rw [chordReflection_apply]
  exact div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).2 hz)

theorem chordReflection_distance_origin {z : ℂ} (hz : z ≠ 0) (y : ℂ) :
    ‖chordReflection z hz y‖ = ‖y‖ :=
  (chordReflection z hz).norm_map y

theorem chordReflection_distance_endpoint {z : ℂ} (hz : z ≠ 0) (y : ℂ) :
    ‖z - chordReflection z hz y‖ = ‖z - y‖ := by
  simpa only [map_sub, chordReflection_endpoint] using
    (chordReflection z hz).norm_map (z - y)

theorem chordReflection_measurePreserving {z : ℂ} (hz : z ≠ 0) :
    MeasurePreserving (chordReflection z hz) :=
  (chordReflection z hz).measurePreserving

/-- The linear span of the chord has measure zero, including both endpoints. -/
theorem volume_chordLine_zero {z : ℂ} (hz : z ≠ 0) :
    (volume : Measure ℂ) (Submodule.span ℝ {z} : Set ℂ) = 0 := by
  have hproper : Submodule.span ℝ {z} ≠ ⊤ := by
    intro htop
    have hin : z * I ∈ Submodule.span ℝ {z} := by rw [htop]; trivial
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hin
    have hrI : (r : ℂ) = I := by
      apply mul_right_cancel₀ hz
      simpa [mul_comm, Complex.real_smul] using hr
    have := congrArg Complex.im hrI
    norm_num at this
  exact Measure.addHaar_submodule volume _ hproper

theorem mem_chordLine_iff {z y : ℂ} (hz : z ≠ 0) :
    y ∈ Submodule.span ℝ {z} ↔ (y / z).im = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    rw [Complex.real_smul, mul_div_cancel_right₀ _ hz, Complex.ofReal_im]
  · intro h
    refine ⟨(y / z).re, ?_⟩
    have hreal : (((y / z).re : ℝ) : ℂ) = y / z := by
      apply Complex.ext
      · simp
      · simp [h]
    rw [Complex.real_smul, hreal, div_mul_cancel₀ _ hz]

/-- Principal endpoint argument around `y`, in units of complete turns. -/
noncomputable def normalizedEndpointAngle (z y : ℂ) : ℝ :=
  Complex.arg ((z - y) / (-y)) / (2 * Real.pi)

theorem normalizedEndpointAngle_mem (z y : ℂ) :
    -1 / 2 ≤ normalizedEndpointAngle z y ∧ normalizedEndpointAngle z y ≤ 1 / 2 := by
  unfold normalizedEndpointAngle
  have hpi : 0 < 2 * Real.pi := by positivity
  constructor
  · apply (le_div_iff₀ hpi).2
    linarith [Complex.neg_pi_lt_arg ((z - y) / -y)]
  · apply (div_le_iff₀ hpi).2
    linarith [Complex.arg_le_pi ((z - y) / -y)]

private theorem endpointRatio_im_ne_zero {z y : ℂ} (hz : z ≠ 0)
    (hy : y ∉ Submodule.span ℝ {z}) : ((z - y) / (-y)).im ≠ 0 := by
  have hy0 : y ≠ 0 := fun h => hy (h.symm ▸ Submodule.zero_mem _)
  have him : (y / z).im ≠ 0 := fun h => hy ((mem_chordLine_iff hz).2 h)
  have hr : (z - y) / (-y) = 1 - (y / z)⁻¹ := by
    rw [inv_div]
    field_simp
    ring
  have hsq : normSq (y / z) ≠ 0 := (Complex.normSq_pos.mpr (div_ne_zero hy0 hz)).ne'
  rw [hr, Complex.sub_im, Complex.one_im, zero_sub, Complex.inv_im, neg_div, neg_neg]
  exact div_ne_zero him hsq

private theorem endpointRatio_reflection {z : ℂ} (hz : z ≠ 0) (y : ℂ) :
    (z - chordReflection z hz y) / (-(chordReflection z hz y)) =
      conj ((z - y) / (-y)) := by
  have hsub : z - chordReflection z hz y = chordReflection z hz (z - y) := by
    rw [map_sub, chordReflection_endpoint]
  have hneg : -(chordReflection z hz y) = chordReflection z hz (-y) := by rw [map_neg]
  rw [hsub, hneg, chordReflection_apply, chordReflection_apply, map_div₀]
  exact mul_div_mul_left _ _ (div_ne_zero hz ((map_ne_zero (starRingEnd ℂ)).2 hz))

theorem normalizedEndpointAngle_reflect {z y : ℂ} (hz : z ≠ 0)
    (hy : y ∉ Submodule.span ℝ {z}) :
    normalizedEndpointAngle z (chordReflection z hz y) = -normalizedEndpointAngle z y := by
  have hnpi : Complex.arg ((z - y) / (-y)) ≠ Real.pi := fun h =>
    endpointRatio_im_ne_zero hz hy (Complex.arg_eq_pi_iff.mp h).2
  unfold normalizedEndpointAngle
  rw [endpointRatio_reflection, Complex.arg_conj, ite_eq_right hnpi, neg_div]

theorem normalizedEndpointAngle_ne_zero {z y : ℂ} (hz : z ≠ 0)
    (hy : y ∉ Submodule.span ℝ {z}) : normalizedEndpointAngle z y ≠ 0 := by
  apply div_ne_zero _ (by positivity)
  exact fun h => endpointRatio_im_ne_zero hz hy (Complex.arg_eq_zero_iff.mp h).2

private theorem ae_off_chordLine {z : ℂ} (hz : z ≠ 0) :
    ∀ᵐ y : ℂ ∂volume, y ∉ Submodule.span ℝ {z} := by
  rw [ae_iff]
  have hset : {y : ℂ | ¬ y ∉ Submodule.span ℝ {z}} =
      (Submodule.span ℝ {z} : Set ℂ) := by
    ext y
    simp
  rw [hset]
  exact volume_chordLine_zero hz

/-- A reflection-invariant bridge coefficient has zero weighted principal angle. -/
theorem integral_weight_mul_endpointAngle_zero {z : ℂ} (hz : z ≠ 0)
    (w : ℂ → ℝ) (hw : ∀ᵐ y : ℂ ∂volume, w (chordReflection z hz y) = w y) :
    (∫ y, w y * normalizedEndpointAngle z y) = 0 := by
  let g : ℂ → ℝ := fun y => w y * normalizedEndpointAngle z y
  have hcomp := (chordReflection_measurePreserving hz).integral_comp
    (chordReflection z hz).toMeasurableEquiv.measurableEmbedding g
  have hneg : (∫ y, g (chordReflection z hz y)) = ∫ y, -g y := by
    apply integral_congr_ae
    filter_upwards [hw, ae_off_chordLine hz] with y hw' hy
    simp only [g, hw', normalizedEndpointAngle_reflect hz hy, mul_neg]
  rw [integral_neg, hcomp] at hneg
  change (∫ y, g y) = 0
  linarith

/-- A reflection-invariant bridge coefficient assigns average (1/2) to the incremental shift. -/
theorem integral_weight_mul_incrementShift {z : ℂ} (hz : z ≠ 0)
    (w : ℂ → ℝ) (hw : ∀ᵐ y : ℂ ∂volume, w (chordReflection z hz y) = w y)
    (hg : Integrable (fun y => w y * normalizedIncrementShift (normalizedEndpointAngle z y))) :
    (∫ y, w y * normalizedIncrementShift (normalizedEndpointAngle z y)) =
      (1 / 2 : ℝ) * ∫ y, w y := by
  let g : ℂ → ℝ := fun y => w y * normalizedIncrementShift (normalizedEndpointAngle z y)
  have hMP := chordReflection_measurePreserving hz
  have hcomp := hMP.integral_comp
    (chordReflection z hz).toMeasurableEquiv.measurableEmbedding g
  have hginv : Integrable (fun y => g (chordReflection z hz y)) :=
    hMP.integrable_comp_of_integrable hg
  have hsum : (∫ y, g y + g (chordReflection z hz y)) = ∫ y, w y := by
    apply integral_congr_ae
    filter_upwards [hw, ae_off_chordLine hz] with y hw' hy
    simp only [g, hw', normalizedEndpointAngle_reflect hz hy, ← mul_add,
      normalizedIncrementShift_reflect (normalizedEndpointAngle_ne_zero hz hy), mul_one]
  rw [integral_add hg hginv, hcomp] at hsum
  change (∫ y, g y) = _
  linarith

#print axioms volume_chordLine_zero
#print axioms normalizedEndpointAngle_reflect
#print axioms integral_weight_mul_endpointAngle_zero
#print axioms integral_weight_mul_incrementShift

end BrownianWinding

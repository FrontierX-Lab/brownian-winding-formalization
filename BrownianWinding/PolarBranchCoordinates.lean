import BrownianWinding.BridgeKernel
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- The direction of the initial endpoint, seen from the observation point. -/
noncomputable def liftedEndpointDirection (x y : ℂ) : ℂ :=
  (x - y) / (‖x - y‖ : ℂ)

/-- Recover the complex endpoint from polar radius and lifted angle. -/
noncomputable def recoverLiftedEndpoint (x y : ℂ) (p : ℝ × ℝ) : ℂ :=
  y + liftedEndpointDirection x y * Complex.polarCoord.symm p

/-- Subtracting the angle of the initial endpoint leaves the observation
point at the origin and the initial direction on the positive real axis. -/
noncomputable def endpointFrame (x y z : ℂ) : ℂ :=
  (‖x - y‖ : ℂ) * ((z - y) / (x - y))

theorem norm_liftedEndpointDirection {x y : ℂ} (hxy : x ≠ y) :
    ‖liftedEndpointDirection x y‖ = 1 := by
  rw [liftedEndpointDirection, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 (sub_ne_zero.mpr hxy))]

private theorem direction_mul_frame {x y : ℂ} (hxy : x ≠ y) (z : ℂ) :
    liftedEndpointDirection x y * endpointFrame x y z = z - y := by
  have hρ : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.2 (sub_ne_zero.mpr hxy))
  unfold liftedEndpointDirection endpointFrame
  field_simp [sub_ne_zero.mpr hxy, hρ] <;> ring

private theorem norm_endpointFrame {x y : ℂ} (hxy : x ≠ y) (z : ℂ) :
    ‖endpointFrame x y z‖ = ‖z - y‖ := by
  have h := congrArg norm (direction_mul_frame hxy z)
  simpa only [norm_mul, norm_liftedEndpointDirection hxy, one_mul] using h

private theorem arg_endpointFrame {x y : ℂ} (hxy : x ≠ y) (z : ℂ) :
    Complex.arg (endpointFrame x y z) = bridgePhi x z y :=
  Complex.arg_real_mul _ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))

theorem measurable_recoverLiftedEndpoint (x y : ℂ) : Measurable (recoverLiftedEndpoint x y) := by
  have h : Continuous (recoverLiftedEndpoint x y) := by
    unfold recoverLiftedEndpoint
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  exact h.measurable

/-- Periodicity holds for every integer sheet, including the negative ones. -/
theorem recoverLiftedEndpoint_add_turn (x y : ℂ) (r φ : ℝ) (k : ℤ) :
    recoverLiftedEndpoint x y (r, φ + (k : ℝ) * (2 * Real.pi)) =
      recoverLiftedEndpoint x y (r, φ) := by
  simp only [recoverLiftedEndpoint, Complex.polarCoord_symm_apply, Prod.fst, Prod.snd,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem recoverLiftedEndpoint_principal {x y : ℂ} (hxy : x ≠ y) (z : ℂ) :
    recoverLiftedEndpoint x y (‖z - y‖, bridgePhi x z y) = z := by
  rw [recoverLiftedEndpoint, Complex.polarCoord_symm_apply]
  change y + liftedEndpointDirection x y *
    ((‖z - y‖ : ℂ) * ((Real.cos (bridgePhi x z y) : ℂ) +
      (Real.sin (bridgePhi x z y) : ℂ) * Complex.I)) = z
  rw [← norm_endpointFrame hxy z, ← arg_endpointFrame hxy z,
    Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.norm_mul_cos_add_sin_mul_I, direction_mul_frame hxy z]
  abel

/-- A measurable domain containing every endpoint whose joining chord avoids y. -/
def principalEndpointDomain (x y : ℂ) : Set ℂ :=
  {z | z ≠ y ∧ bridgePhi x z y ∈ Ioo (-Real.pi) Real.pi}

theorem measurable_bridgePhi_fixed (x y : ℂ) : Measurable (fun z : ℂ => bridgePhi x z y) := by
  change Measurable (Complex.arg ∘ fun z : ℂ => (z - y) / (x - y))
  exact Complex.measurable_arg.comp (by fun_prop)

theorem measurableSet_principalEndpointDomain (x y : ℂ) :
    MeasurableSet (principalEndpointDomain x y) :=
  (measurableSet_singleton y).compl.inter
    (measurableSet_Ioo.preimage (measurable_bridgePhi_fixed x y))

theorem mem_principalEndpointDomain_of_off_chord {x z y : ℂ}
    (hy : y ∉ segment ℝ x z) : z ∈ principalEndpointDomain x y := by
  refine ⟨?_, bridgePhi_mem_Ioo hy⟩
  intro h
  subst z
  exact hy (right_mem_segment ℝ x y)

/-- On the open principal chart, planar radius and principal phase are the
coordinates of the recovered endpoint. -/
theorem recoverLiftedEndpoint_chart {x y : ℂ} (hxy : x ≠ y)
    {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    let z := recoverLiftedEndpoint x y p
    ‖z - y‖ = p.1 ∧ bridgePhi x z y = p.2 := by
  let z := recoverLiftedEndpoint x y p
  have hp' : p ∈ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact hp
  have hF : endpointFrame x y z = Complex.polarCoord.symm p := by
    have hu : liftedEndpointDirection x y ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_liftedEndpointDirection hxy]; exact one_ne_zero)
    apply mul_left_cancel₀ hu
    rw [direction_mul_frame hxy z]
    dsimp only [z, recoverLiftedEndpoint]
    abel
  have h := Complex.polarCoord.right_inv hp'
  rw [← hF, Complex.polarCoord_apply, norm_endpointFrame hxy z, arg_endpointFrame hxy z] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Rotate the principal polar chart and translate it to the observation
point, preserving the planar area measure. -/
theorem lintegral_recoverLiftedEndpoint {x y : ℂ} (hxy : x ≠ y)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * f (recoverLiftedEndpoint x y p)) =
      ∫⁻ z : ℂ, f z := by
  let a : Circle := ⟨liftedEndpointDirection x y,
    mem_sphere_zero_iff_norm.mpr (norm_liftedEndpointDirection hxy)⟩
  let T : ℂ → ℂ := (fun z : ℂ => y + z) ∘ (rotation a : ℂ → ℂ)
  have hT : MeasurePreserving T volume volume :=
    (measurePreserving_add_left volume y).comp (rotation a).measurePreserving
  have hRecover (p : ℝ × ℝ) : T (Complex.polarCoord.symm p) = recoverLiftedEndpoint x y p := by
    change y + rotation a (Complex.polarCoord.symm p) = _
    rw [rotation_apply]
    rfl
  calc
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * f (T (Complex.polarCoord.symm p)) := by
      apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p _
      change ENNReal.ofReal p.1 * f (recoverLiftedEndpoint x y p) =
        ENNReal.ofReal p.1 * f (T (Complex.polarCoord.symm p))
      rw [hRecover p]
    _ = ∫⁻ z : ℂ, f (T z) := Complex.lintegral_comp_polarCoord_symm (fun z => f (T z))
    _ = _ := hT.lintegral_comp hf

/-- The kth open lift of the principal polar chart. -/
def liftedPolarBranch (k : ℤ) : Set (ℝ × ℝ) :=
  {p | (p.1, p.2 - (k : ℝ) * (2 * Real.pi)) ∈ polarCoord.target}

theorem measurableSet_liftedPolarBranch (k : ℤ) : MeasurableSet (liftedPolarBranch k) :=
  polarCoord.open_target.measurableSet.preimage
    (show Measurable (fun p : ℝ × ℝ => (p.1, p.2 - (k : ℝ) * (2 * Real.pi))) by fun_prop)

theorem lintegral_liftedPolarBranch_shift (k : ℤ) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p in liftedPolarBranch k, f p) =
      ∫⁻ p in polarCoord.target, f (p.1, p.2 + (k : ℝ) * (2 * Real.pi)) := by
  let a : ℝ × ℝ := (0, (k : ℝ) * (2 * Real.pi))
  let T : ℝ × ℝ → ℝ × ℝ := fun p => a + p
  have hT : MeasurePreserving T volume volume := measurePreserving_add_left volume a
  have hE : T ⁻¹' liftedPolarBranch k = polarCoord.target := by
    ext p
    change (0 + p.1, (k : ℝ) * (2 * Real.pi) + p.2 - (k : ℝ) * (2 * Real.pi)) ∈
      polarCoord.target ↔ p ∈ polarCoord.target
    simp only [zero_add, add_sub_cancel_left]
  have h := hT.setLIntegral_comp_preimage (measurableSet_liftedPolarBranch k) hf
  rw [hE] at h
  refine h.symm.trans ?_
  apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p _
  change f ((0, (k : ℝ) * (2 * Real.pi)) + p) = f (p.1, p.2 + (k : ℝ) * (2 * Real.pi))
  apply congrArg f
  apply Prod.ext
  · change (0 : ℝ) + p.1 = p.1
    exact zero_add _
  · change (k : ℝ) * (2 * Real.pi) + p.2 = p.2 + (k : ℝ) * (2 * Real.pi)
    exact add_comm _ _

/-- A lifted angle with principal phase strictly between the cut points
belongs to exactly the branch indexed by its winding. -/
theorem mem_liftedPolarBranch_iff {r φ : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) (k l : ℤ) :
    (r, φ + (l : ℝ) * (2 * Real.pi)) ∈ liftedPolarBranch k ↔ l = k := by
  constructor
  · intro hp
    change 0 < r ∧ -Real.pi < φ + (l : ℝ) * (2 * Real.pi) - (k : ℝ) * (2 * Real.pi) ∧
      φ + (l : ℝ) * (2 * Real.pi) - (k : ℝ) * (2 * Real.pi) < Real.pi at hp
    rcases lt_trichotomy l k with hlt | heq | hgt
    · have hcast : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l + 1 ≤ k by omega)
      have hm := mul_le_mul_of_nonneg_right hcast (show 0 ≤ 2 * Real.pi by positivity)
      linarith only [hm, hφ.2, hp.2.1]
    · exact heq
    · have hcast : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
      have hm := mul_le_mul_of_nonneg_right hcast (show 0 ≤ 2 * Real.pi by positivity)
      linarith only [hm, hφ.1, hp.2.2]
  · intro hl
    subst l
    change (r, φ + (k : ℝ) * (2 * Real.pi) - (k : ℝ) * (2 * Real.pi)) ∈ polarCoord.target
    rw [add_sub_cancel_right]
    exact ⟨hr, hφ⟩

end BrownianWinding

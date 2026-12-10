import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- An approximation by a leading density off a finite-volume set, where the
original density is bounded by one on the exceptional set. -/
theorem integral_error_le_of_off_exceptional {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Set Ω) (hT : MeasurableSet T) (hTf : μ T ≠ ∞)
    (p A m : Ω → ℝ) (hp : Integrable p μ) (hA : Integrable A μ) (hm : Integrable m μ)
    (hp₀ : ∀ y, 0 ≤ p y) (hp₁ : ∀ y, p y ≤ 1) (hA₀ : ∀ y, 0 ≤ A y) (hm₀ : ∀ y, 0 ≤ m y)
    {s b η : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (herr : ∀ y ∉ T, |s * p y - A y| ≤ b * A y + s * η * m y) :
    |s * (∫ y, p y ∂μ) - ∫ y in Tᶜ, A y ∂μ| ≤
      b * (∫ y, A y ∂μ) + s * η * (∫ y, m y ∂μ) + s * μ.real T := by
  have hSplit : s * (∫ y, p y ∂μ) - ∫ y in Tᶜ, A y ∂μ =
      (∫ y in Tᶜ, s * p y - A y ∂μ) + s * (∫ y in T, p y ∂μ) := by
    rw [integral_sub (hp.integrableOn.const_mul _) hA.integrableOn, integral_const_mul,
      ← integral_add_compl hT hp]
    ring
  have hInner :
      |∫ y in Tᶜ, s * p y - A y ∂μ| ≤ b * (∫ y, A y ∂μ) + s * η * (∫ y, m y ∂μ) := by
    have hJ : IntegrableOn (fun y => s * p y - A y) Tᶜ μ :=
      (hp.integrableOn.const_mul _).sub hA.integrableOn
    have hK : IntegrableOn (fun y => b * A y + s * η * m y) Tᶜ μ :=
      (hA.integrableOn.const_mul _).add (hm.integrableOn.const_mul _)
    calc
      _ ≤ ∫ y in Tᶜ, |s * p y - A y| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := μ.restrict Tᶜ) (fun y => s * p y - A y))
      _ ≤ ∫ y in Tᶜ, b * A y + s * η * m y ∂μ := by
        have hAbs : IntegrableOn (fun y => |s * p y - A y|) Tᶜ μ := by
          change Integrable (fun y => |s * p y - A y|) (μ.restrict Tᶜ)
          simpa only [Real.norm_eq_abs] using hJ.norm
        exact setIntegral_mono_on hAbs hK hT.compl herr
      _ ≤ ∫ y, b * A y + s * η * m y ∂μ := by
        apply setIntegral_le_integral ((hA.const_mul _).add (hm.const_mul _))
        exact ae_of_all _ fun y =>
          add_nonneg (mul_nonneg hb (hA₀ y)) (mul_nonneg (mul_nonneg hs hη) (hm₀ y))
      _ = _ := by rw [integral_add (hA.const_mul _) (hm.const_mul _), integral_const_mul, integral_const_mul]
  have hSmall : 0 ≤ ∫ y in T, p y ∂μ := integral_nonneg hp₀
  have hTube : (∫ y in T, p y ∂μ) ≤ μ.real T := by
    have hConst : IntegrableOn (fun _ : Ω => (1 : ℝ)) T μ := integrableOn_const hTf
    exact (integral_mono hp.integrableOn hConst hp₁).trans_eq (by simp [Measure.real])
  rw [hSplit]
  refine (abs_add_le _ _).trans (add_le_add hInner ?_)
  rw [abs_of_nonneg (mul_nonneg hs hSmall)]
  exact mul_le_mul_of_nonneg_left hTube hs

end BrownianWinding

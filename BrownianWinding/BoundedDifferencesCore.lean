import BrownianWinding.BoundedOscillation
import Mathlib.MeasureTheory.Integral.Prod

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

private theorem integrable_of_abs_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (K : ℝ) (hK : ∀ x, |f x| ≤ K) : Integrable f P := by
  apply (integrable_const K).mono' hf.aestronglyMeasurable
  exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hK x

/-- A Fubini step for the bounded-differences proof. The deviation from the
mean given the first coordinate and the deviation of that mean have additive
sub-Gaussian parameters. -/
theorem subgaussian_centered_prod
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : A × B → ℝ) (hf : Measurable f) (K : ℝ) (hK : ∀ p, |f p| ≤ K)
    (c₀ c₁ : ℝ≥0)
    (hFirst : HasSubgaussianMGF
      (fun a => (∫ b, f (a,b) ∂Q) - ∫ p, f p ∂P.prod Q) c₀ P)
    (hSecond : ∀ a, HasSubgaussianMGF
      (fun b => f (a,b) - ∫ b', f (a,b') ∂Q) c₁ Q) :
    HasSubgaussianMGF (fun p => f p - ∫ r, f r ∂P.prod Q) (c₀ + c₁) (P.prod Q) := by
  let M := ∫ p, f p ∂P.prod Q
  let μ (a : A) := ∫ b, f (a,b) ∂Q
  have hi (t : ℝ) : Integrable (fun p => Real.exp (t * (f p - M))) (P.prod Q) := by
    apply integrable_of_abs_bound (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hf.sub measurable_const))) (Real.exp (|t| * (K + |M|)))
    intro p
    change |Real.exp (t * (f p - M))| ≤ Real.exp (|t| * (K + |M|))
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hsub : |f p - M| ≤ K + |M| := (abs_sub _ _).trans (add_le_add (hK p) le_rfl)
    calc
      _ ≤ |t * (f p - M)| := le_abs_self _
      _ = |t| * |f p - M| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
  refine ⟨hi, ?_⟩
  intro t
  let e₂ := Real.exp ((c₁ : ℝ) * t ^ 2 / 2)
  let G (p : A × B) := Real.exp (t * (f p - M))
  let H (a : A) := Real.exp (t * (μ a - M))
  have hInner (a : A) : (∫ b, G (a,b) ∂Q) ≤ H a * e₂ := by
    calc
      _ = H a * ∫ b, Real.exp (t * (f (a,b) - μ a)) ∂Q := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all Q (fun b => by
          dsimp only [G, H]
          rw [← Real.exp_add]
          congr 1
          ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hSecond a).mgf_le t) (Real.exp_pos _).le
  change (∫ p, G p ∂P.prod Q) ≤ _
  rw [integral_prod _ (hi t)]
  calc
    _ ≤ ∫ a, H a * e₂ ∂P :=
      integral_mono (hi t).integral_prod_left ((hFirst.integrable_exp_mul t).mul_const _) hInner
    _ = (∫ a, H a ∂P) * e₂ := integral_mul_const _ _
    _ ≤ Real.exp ((c₀ : ℝ) * t ^ 2 / 2) * e₂ :=
      mul_le_mul_of_nonneg_right (hFirst.mgf_le t) (Real.exp_pos _).le
    _ = _ := by
      dsimp [e₂]
      rw [← Real.exp_add]
      congr 1
      ring

#print axioms subgaussian_centered_of_oscillation
#print axioms subgaussian_centered_prod

end BrownianWinding

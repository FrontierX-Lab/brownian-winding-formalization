import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

theorem integrable_mul_bounded_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g f : Ω → ℝ} (hg : Integrable g P) (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    Integrable (fun y => f y * g y) P := by
  refine (hg.norm.const_mul M).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul, Real.norm_eq_abs (f y)]
  exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)

/-- The same pointwise comparison controls every bounded real spatial test.
The exceptional-region terms retain both the sector density bound and the
full leading coefficient mass on that region. -/
theorem weighted_density_integral_error_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Set Ω) (hT : MeasurableSet T) (hTf : P T ≠ ∞)
    (p A m f : Ω → ℝ) (hp : Integrable p P) (hA : Integrable A P) (hm : Integrable m P)
    (hp₀ : ∀ y, 0 ≤ p y) (hp₁ : ∀ y, p y ≤ 1) (hA₀ : ∀ y, 0 ≤ A y)
    (hm₀ : ∀ y, 0 ≤ m y) (hf : Measurable f) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ y, |f y| ≤ M)
    {s b η : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (herr : ∀ y ∉ T, |s * p y - A y| ≤ b * A y + s * η * m y) :
    |s * (∫ y, f y * p y ∂P) - ∫ y, f y * A y ∂P| ≤
      M * (b * (∫ y, A y ∂P) + s * η * (∫ y, m y ∂P) +
        s * P.real T + ∫ y in T, A y ∂P) := by
  let e (y : Ω) := s * p y - A y
  let H (y : Ω) := f y * e y
  have he : Integrable e P := (hp.const_mul s).sub hA
  have hH : Integrable H P := integrable_mul_bounded_left he hf hM
  have hfp := integrable_mul_bounded_left hp hf hM
  have hfA := integrable_mul_bounded_left hA hf hM
  have hEq : (∫ y, H y ∂P) = s * (∫ y, f y * p y ∂P) - ∫ y, f y * A y ∂P := by
    have hRewrite (y : Ω) : H y = s * (f y * p y) - f y * A y := by
      unfold H e
      ring
    simp_rw [hRewrite, integral_sub (hfp.const_mul s) hfA, integral_const_mul]
  have hOutside :
      (∫ y in Tᶜ, |H y| ∂P) ≤
        M * (b * (∫ y, A y ∂P) + s * η * (∫ y, m y ∂P)) := by
    let G (y : Ω) := b * A y + s * η * m y
    have hG : Integrable G P := (hA.const_mul b).add (hm.const_mul (s * η))
    have hG₀ (y : Ω) : 0 ≤ G y := by
      exact add_nonneg (mul_nonneg hb (hA₀ y))
        (mul_nonneg (mul_nonneg hs hη) (hm₀ y))
    calc
      _ ≤ ∫ y in Tᶜ, M * G y ∂P := by
        apply setIntegral_mono_on hH.integrableOn.abs (hG.const_mul M).integrableOn hT.compl
        intro y hy
        change |H y| ≤ M * G y
        rw [show |H y| = |f y| * |e y| by simp only [H, abs_mul]]
        exact mul_le_mul (hM y) (herr y hy) (abs_nonneg _) hM₀
      _ ≤ ∫ y, M * G y ∂P :=
        setIntegral_le_integral (hG.const_mul M) (ae_of_all _ fun y => mul_nonneg hM₀ (hG₀ y))
      _ = _ := by
        rw [integral_const_mul]
        unfold G
        rw [integral_add (hA.const_mul b) (hm.const_mul (s * η)),
          integral_const_mul, integral_const_mul]
  have hInside :
      (∫ y in T, |H y| ∂P) ≤ M * (s * P.real T + ∫ y in T, A y ∂P) := by
    have hS : IntegrableOn (fun _ : Ω => s) T P := integrableOn_const hTf
    have hPoint (y : Ω) : |e y| ≤ s + A y := by
      calc
        _ ≤ |s * p y| + |A y| := abs_sub _ _
        _ = s * p y + A y := by
          rw [abs_of_nonneg (mul_nonneg hs (hp₀ y)), abs_of_nonneg (hA₀ y)]
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (hp₁ y) hs]
    calc
      _ ≤ ∫ y in T, M * (s + A y) ∂P := by
        apply setIntegral_mono_on hH.integrableOn.abs ((hS.add hA.integrableOn).const_mul M) hT
        intro y hy
        change |H y| ≤ M * (s + A y)
        rw [show |H y| = |f y| * |e y| by simp only [H, abs_mul]]
        exact mul_le_mul (hM y) (hPoint y) (abs_nonneg _) hM₀
      _ = _ := by
        rw [integral_const_mul, integral_add hS hA.integrableOn, setIntegral_const, smul_eq_mul]
        ring
  rw [← hEq]
  calc
    _ ≤ ∫ y, |H y| ∂P := abs_integral_le_integral_abs
    _ = (∫ y in Tᶜ, |H y| ∂P) + ∫ y in T, |H y| ∂P :=
      (integral_add_compl hT.compl hH.abs).symm.trans (by simp)
    _ ≤ _ := by linarith only [add_le_add hOutside hInside]

/-- Removing coefficient mass before integrating a bounded real test costs
at most its uniform bound times the removed mass. -/
theorem weighted_coefficient_defect_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Set Ω) (hT : MeasurableSet T)
    (A B f : Ω → ℝ) (hA : Integrable A P) (hB : Integrable B P)
    (hB₀ : ∀ y, 0 ≤ B y) (hBA : ∀ y, B y ≤ A y) (hf : Measurable f)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ y, |f y| ≤ M) :
    |(∫ y, f y * A y ∂P) - ∫ y in Tᶜ, f y * B y ∂P| ≤
      M * ((∫ y, (A y - B y) ∂P) + ∫ y in T, A y ∂P) := by
  have hfA := integrable_mul_bounded_left hA hf hM
  have hfB := integrable_mul_bounded_left hB hf hM
  have hfDiff := integrable_mul_bounded_left (hA.sub hB) hf hM
  have hDiff :
      (∫ y, f y * A y ∂P) - ∫ y in Tᶜ, f y * B y ∂P =
        (∫ y, f y * (A y - B y) ∂P) + (∫ y in T, f y * B y ∂P) := by
    simp_rw [mul_sub, integral_sub hfA hfB]
    rw [← integral_add_compl hT hfB]
    ring
  have hIntegral :
      |∫ y, f y * (A y - B y) ∂P| ≤ M * ∫ y, (A y - B y) ∂P := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    apply integral_mono_ae hfDiff.abs ((hA.sub hB).const_mul M)
    exact ae_of_all _ fun y => by
      change |f y * (A y - B y)| ≤ M * (A y - B y)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hBA y))]
      exact mul_le_mul_of_nonneg_right (hM y) (sub_nonneg.mpr (hBA y))
  have hRestricted :
      |∫ y in T, f y * B y ∂P| ≤ M * ∫ y in T, A y ∂P := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    apply integral_mono_ae hfB.integrableOn.abs (hA.integrableOn.const_mul M)
    exact ae_of_all _ fun y => by
      change |f y * B y| ≤ M * A y
      rw [abs_mul, abs_of_nonneg (hB₀ y)]
      exact mul_le_mul (hM y) (hBA y) (hB₀ y) hM₀
  rw [hDiff]
  exact (abs_add_le _ _).trans ((add_le_add hIntegral hRestricted).trans_eq (by ring))

#print axioms weighted_density_integral_error_le
#print axioms weighted_coefficient_defect_le

end BrownianWinding

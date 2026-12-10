import BrownianWinding.Paths
import BrownianWinding.EndpointIndependence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace BrownianWinding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

private theorem abs_arg_one_add_le (v : ℂ) : |Complex.arg (1 + v)| ≤ 2 * Real.pi * ‖v‖ := by
  by_cases hlarge : (1 / 2 : ℝ) ≤ ‖v‖
  · exact (Complex.abs_arg_le_pi _).trans
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hlarge) Real.pi_pos.le])
  · have hsmall : ‖v‖ < 1 / 2 := lt_of_not_ge hlarge
    have hre : (1 / 2 : ℝ) ≤ (1 + v).re := by
      rw [Complex.add_re, Complex.one_re]
      linarith [(abs_le.mp (Complex.abs_re_le_norm v)).1]
    have hnorm : (1 / 2 : ℝ) ≤ ‖1 + v‖ := hre.trans (Complex.re_le_norm _)
    have hnorm₀ : 0 < ‖1 + v‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hnorm
    have hin : |Complex.arg (1 + v)| ≤ Real.pi / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith only [hre])
    have hsin := Real.mul_abs_le_abs_sin hin
    rw [Complex.sin_arg, abs_div, abs_of_pos hnorm₀, Complex.add_im, Complex.one_im, zero_add] at hsin
    have hdiv : |v.im| / ‖1 + v‖ ≤ 2 * ‖v‖ := by
      rw [div_le_iff₀ hnorm₀]
      exact (Complex.abs_im_le_norm _).trans
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hnorm) (norm_nonneg v)])
    have hprod := mul_le_mul_of_nonneg_left (hsin.trans hdiv) Real.pi_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero] at hprod
    nlinarith only [hprod, mul_nonneg Real.pi_pos.le (norm_nonneg v)]

private theorem gaussianIncrement_norm_sq (v : ℝ≥0) :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) (gaussianIncrement v) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 ∂gaussianIncrement v) = 2 * (v : ℝ) := by
  let A : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  let γ : Measure ℝ := gaussianReal 0 v
  have hmap : gaussianIncrement v = (γ.prod γ).map A := by
    unfold gaussianIncrement γ
    congr 1
    funext p
    exact (Complex.equivRealProdCLM_symm_apply p).symm
  have hmeasure : Measurable (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  have hformula (p : ℝ × ℝ) : ‖A p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    change ‖Complex.equivRealProdCLM.symm p‖ ^ 2 = _
    rw [Complex.sq_norm, Complex.equivRealProdCLM_symm_apply]
    simp [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, pow_two]
  have hOne : Integrable (fun x : ℝ => x ^ 2) γ :=
    (memLp_id_gaussianReal (2 : ℝ≥0)).integrable_sq
  have hFst : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (γ.prod γ) := by
    exact hOne.comp_fst γ
  have hSnd : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) (γ.prod γ) := by
    exact hOne.comp_snd γ
  have hReal : (∫ x : ℝ, x ^ 2 ∂γ) = v := by
    have hVar := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at hVar
    change (∫ x : ℝ, (x - ∫ t : ℝ, t ∂gaussianReal 0 v) ^ 2 ∂gaussianReal 0 v) = v at hVar
    simpa [γ, integral_id_gaussianReal] using hVar
  rw [hmap]
  constructor
  · rw [integrable_map_measure hmeasure.aestronglyMeasurable A.continuous.measurable.aemeasurable]
    change Integrable (fun p => ‖A p‖ ^ 2) (γ.prod γ)
    simp_rw [hformula]
    exact hFst.add hSnd
  · rw [integral_map A.continuous.measurable.aemeasurable hmeasure.aestronglyMeasurable]
    change (∫ p, ‖A p‖ ^ 2 ∂γ.prod γ) = _
    simp_rw [hformula]
    rw [integral_add hFst hSnd, integral_fun_fst (fun t : ℝ => t ^ 2),
      integral_fun_snd (fun t : ℝ => t ^ 2), probReal_univ, one_smul, hReal, two_mul]

theorem gaussianAngle_secondMoment :
    ∃ C > 0, ∀ {h : ℝ≥0}, 0 < h → ∀ (z y : ℂ), z ≠ y →
      (∫ v, (Complex.arg ((z + v - y) / (z - y))) ^ 2 ∂gaussianIncrement h) ≤
        C * min 1 ((h : ℝ) / ‖z - y‖ ^ 2) := by
  refine ⟨8 * Real.pi ^ 2, by positivity, ?_⟩
  intro h _ z y hzy
  let d := z - y
  have hd : d ≠ 0 := sub_ne_zero.mpr hzy
  have hd₀ : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let f (v : ℂ) := (Complex.arg ((z + v - y) / (z - y))) ^ 2
  let ν := gaussianIncrement h
  have : IsGaussian ν := gaussianIncrement_isGaussian h
  have hMeas : Measurable f := by
    dsimp [f]
    fun_prop
  have h₀ : 0 ≤ᵐ[ν] f := ae_of_all _ (fun v => sq_nonneg _)
  have hπ : (∫ v, f v ∂ν) ≤ Real.pi ^ 2 := by
    have hdom : ∀ᵐ v ∂ν, f v ≤ Real.pi ^ 2 := ae_of_all _ (fun v => by
      dsimp [f]
      exact sq_le_sq.mpr (by simpa [abs_of_pos Real.pi_pos] using
        (Complex.abs_arg_le_pi ((z + v - y) / (z - y)))))
    calc
      _ ≤ ∫ _v : ℂ, Real.pi ^ 2 ∂ν := integral_mono_of_nonneg h₀ (integrable_const _) hdom
      _ = Real.pi ^ 2 := by simp
  obtain ⟨hInt, hVal⟩ := gaussianIncrement_norm_sq h
  let A := (2 * Real.pi) ^ 2 / ‖d‖ ^ 2
  have hdom : ∀ᵐ v ∂ν, f v ≤ A * ‖v‖ ^ 2 := ae_of_all _ (fun v => by
    have heq : (z + v - y) / (z - y) = 1 + v / d := by
      dsimp [d]
      field_simp [sub_ne_zero.mpr hzy]
      ring
    dsimp only [f]
    rw [heq]
    have hs := abs_arg_one_add_le (v / d)
    rw [norm_div] at hs
    have hpos : 0 ≤ 2 * Real.pi * (‖v‖ / ‖d‖) := by positivity
    calc
      _ ≤ (2 * Real.pi * (‖v‖ / ‖d‖)) ^ 2 :=
        sq_le_sq.mpr (by simpa only [abs_of_nonneg hpos] using hs)
      _ = A * ‖v‖ ^ 2 := by dsimp [A]; ring)
  have hQuad : (∫ v, f v ∂ν) ≤ 8 * Real.pi ^ 2 * ((h : ℝ) / ‖d‖ ^ 2) := by
    calc
      _ ≤ ∫ v : ℂ, A * ‖v‖ ^ 2 ∂ν := integral_mono_of_nonneg h₀ (hInt.const_mul _) hdom
      _ = _ := by rw [integral_const_mul, hVal]; dsimp [A]; ring
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 8 * Real.pi ^ 2)]
  exact le_min (hπ.trans (by nlinarith [sq_nonneg Real.pi])) hQuad

#print axioms gaussianAngle_secondMoment

end BrownianWinding

import BrownianWinding.ChordReflection
import BrownianWinding.GaussianHeatDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace BrownianWinding

open ProbabilityTheory MeasureTheory Set Metric Complex
open scoped ComplexConjugate ENNReal NNReal

/-- The real axis is null for planar Lebesgue measure, via the two real coordinates. -/
private theorem ae_im_ne_zero_volume : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 := by
  have hReal : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    have hNull : (volume : Measure ℝ) ({0} : Set ℝ) = 0 := measure_singleton 0
    simpa only [mem_singleton_iff] using measure_eq_zero_iff_ae_notMem.1 hNull
  have hProd : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by
    change ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod (volume : Measure ℝ), p.2 ≠ 0
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae hReal
  simpa only [Complex.measurableEquivRealProd_apply] using
    Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hProd

/-- Rotate the chord to the real axis to locate the exceptional null set. -/
theorem ae_gaussianIncrement_im_div_ne_zero {h : ℝ≥0} (hh : h ≠ 0) {d : ℂ} (hd : d ≠ 0) :
    ∀ᵐ v ∂gaussianIncrement h, (v / d).im ≠ 0 := by
  let u : Circle := ⟨(‖d‖ : ℂ) / d, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg d),
      div_self (norm_ne_zero_iff.mpr hd)])⟩
  let e := rotation u
  have he : ∀ᵐ v : ℂ ∂volume, (e v).im ≠ 0 :=
    e.measurePreserving.quasiMeasurePreserving.ae ae_im_ne_zero_volume
  have hVol : ∀ᵐ v : ℂ ∂volume, (v / d).im ≠ 0 := by
    filter_upwards [he] with v hv
    intro h
    apply hv
    have hRot : e v = (‖d‖ : ℂ) * (v / d) := by
      change rotation u v = _
      rw [rotation_apply]
      change ((‖d‖ : ℂ) / d) * v = (‖d‖ : ℂ) * (v / d)
      simp only [div_eq_mul_inv]
      ring
    rw [hRot, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h]
    ring
  have hAC : gaussianIncrement h ≪ (volume : Measure ℂ) := by
    rw [gaussianIncrement_density h hh]
    exact withDensity_absolutelyContinuous _ _
  exact hAC.ae_le hVol

private theorem arg_gaussian_step_reflect {d v : ℂ} (hd : d ≠ 0) (hv : (v / d).im ≠ 0) :
    Complex.arg (1 + chordReflection d hd v / d) = -Complex.arg (1 + v / d) := by
  have hConj : conj d ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hd
  have hRatio : 1 + chordReflection d hd v / d = conj (1 + v / d) := by
    rw [map_add, map_one, map_div₀, chordReflection_apply hd]
    congr 1
    field_simp [hd, hConj] <;> ring
  have hBranch : Complex.arg (1 + v / d) ≠ Real.pi := by
    intro h
    exact hv (by simpa only [Complex.add_im, Complex.one_im, zero_add] using (Complex.arg_eq_pi_iff.mp h).2)
  rw [hRatio, Complex.arg_conj, if_neg hBranch]

/-- The principal angle of one translated centered Gaussian increment is
integrable and centered away from the reference point. -/
theorem gaussianAngle_one_add_integrable_mean_zero {h : ℝ≥0} (hh : 0 < h) {d : ℂ} (hd : d ≠ 0) :
    Integrable (fun v : ℂ => Complex.arg (1 + v / d)) (gaussianIncrement h) ∧
      (∫ v, Complex.arg (1 + v / d) ∂gaussianIncrement h) = 0 := by
  let P := gaussianIncrement h
  let f (v : ℂ) := Complex.arg (1 + v / d)
  let e := chordReflection d hd
  have hMap : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
  letI : IsProbabilityMeasure P := by
    unfold P gaussianIncrement
    exact (Measure.isProbabilityMeasure_map_iff hMap.aemeasurable).2 inferInstance
  have hfM : Measurable f := Complex.measurable_arg.comp
    ((measurable_const (a := (1 : ℂ))).add (measurable_id.div_const d))
  have hf : Integrable f P := by
    apply (integrable_const Real.pi).mono' hfM.aestronglyMeasurable
    exact ae_of_all _ (fun v => by simpa only [f, Real.norm_eq_abs] using Complex.abs_arg_le_pi (1 + v / d))
  have hPres : MeasurePreserving e P P := gaussianIncrement_measurePreserving_linearIsometry hh.ne' e
  have hComp := hPres.integral_comp e.toMeasurableEquiv.measurableEmbedding f
  have hOdd : (∫ v, f (e v) ∂P) = ∫ v, -f v ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_gaussianIncrement_im_div_ne_zero hh.ne' hd] with v hv
    exact arg_gaussian_step_reflect hd hv
  rw [hComp, integral_neg] at hOdd
  refine ⟨hf, ?_⟩
  change (∫ v, f v ∂P) = 0
  linarith only [hOdd]

/-- The exact ratio used by the §5 polygonal winding martingale. -/
theorem gaussianAngle_integrable_mean_zero {h : ℝ≥0} (hh : 0 < h)
    (z y : ℂ) (hzy : z ≠ y) :
    Integrable (fun v => Complex.arg ((z + v - y) / (z - y))) (gaussianIncrement h) ∧
      (∫ v, Complex.arg ((z + v - y) / (z - y)) ∂gaussianIncrement h) = 0 := by
  have hd := sub_ne_zero.mpr hzy
  have hEq (v : ℂ) : (z + v - y) / (z - y) = 1 + v / (z - y) := by
    rw [show z + v - y = (z - y) + v by ring, add_div, div_self hd]
  simpa only [hEq] using (gaussianAngle_one_add_integrable_mean_zero hh hd)


end BrownianWinding

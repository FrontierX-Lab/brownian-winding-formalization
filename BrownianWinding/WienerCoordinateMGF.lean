import BrownianWinding.EndpointIndependence
import Mathlib.Probability.Moments.Basic

namespace BrownianWinding

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Either real coordinate of a planar complex path. -/
def planarCoordinate (imaginary : Bool) (z : ℂ) : ℝ :=
  if imaginary then z.im else z.re

theorem continuous_planarCoordinate (imaginary : Bool) : Continuous (planarCoordinate imaginary) := by
  cases imaginary
  · exact Complex.continuous_re
  · exact Complex.continuous_im

@[simp] theorem planarCoordinate_zero (imaginary : Bool) : planarCoordinate imaginary 0 = 0 := by
  cases imaginary <;> simp [planarCoordinate]

theorem planarCoordinate_sub (imaginary : Bool) (z w : ℂ) :
    planarCoordinate imaginary (z - w) = planarCoordinate imaginary z - planarCoordinate imaginary w := by
  cases imaginary <;> simp [planarCoordinate]

theorem gaussianIncrement_map_planarCoordinate (v : ℝ≥0) (imaginary : Bool) :
    (gaussianIncrement v).map (planarCoordinate imaginary) = gaussianReal 0 v := by
  unfold gaussianIncrement
  have hm : Measurable (fun xy : ℝ × ℝ => (xy.1 : ℂ) + (xy.2 : ℂ) * Complex.I) := by fun_prop
  rw [Measure.map_map (continuous_planarCoordinate imaginary).measurable hm]
  cases imaginary
  · have h : planarCoordinate false ∘ (fun xy : ℝ × ℝ => (xy.1 : ℂ) + (xy.2 : ℂ) * Complex.I) =
      Prod.fst := by
      funext xy
      simp [planarCoordinate, Function.comp_def, Complex.add_re, Complex.mul_re]
    rw [h, Measure.map_fst_prod, measure_univ, one_smul]
  · have h : planarCoordinate true ∘ (fun xy : ℝ × ℝ => (xy.1 : ℂ) + (xy.2 : ℂ) * Complex.I) =
      Prod.snd := by
      funext xy
      simp [planarCoordinate, Function.comp_def, Complex.add_im, Complex.mul_im]
    rw [h, Measure.map_snd_prod, measure_univ, one_smul]

theorem wiener_coordinate_incrementLaw {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (imaginary : Bool) {s t : unitInterval} (hst : s ≤ t) :
    HasLaw (fun w : PlanarPath => planarCoordinate imaginary (w t - w s))
      (gaussianReal 0 ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hst⟩) μ := by
  have hm : Measurable (fun w : PlanarPath => w t - w s) :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  have hC := (continuous_planarCoordinate imaginary).measurable
  refine ⟨(hC.comp hm).aemeasurable, ?_⟩
  let v : ℝ≥0 := ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hst⟩
  change Measure.map (planarCoordinate imaginary ∘ _) μ = gaussianReal 0 v
  calc
    _ = Measure.map (planarCoordinate imaginary) (Measure.map (fun w => w t - w s) μ) :=
      (Measure.map_map hC hm).symm
    _ = Measure.map (planarCoordinate imaginary) (gaussianIncrement v) :=
      congrArg (Measure.map (planarCoordinate imaginary)) (hμ.gaussianIncrements s t hst)
    _ = _ := gaussianIncrement_map_planarCoordinate v imaginary

theorem wiener_coordinate_evalLaw {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (imaginary : Bool) (t : unitInterval) :
    HasLaw (fun w : PlanarPath => planarCoordinate imaginary (w t))
      (gaussianReal 0 ⟨(t : ℝ), t.2.1⟩) μ := by
  have ht : (0 : unitInterval) ≤ t := t.2.1
  have h := wiener_coordinate_incrementLaw hμ imaginary (s := 0) (t := t) ht
  have he : (fun w : PlanarPath => planarCoordinate imaginary (w t - w 0)) =ᵐ[μ]
      (fun w : PlanarPath => planarCoordinate imaginary (w t)) := by
    filter_upwards [hμ.startsAtZero] with w hw
    simp [hw]
  have hv : (⟨(t : ℝ) - ((0 : unitInterval) : ℝ), sub_nonneg.mpr ht⟩ : ℝ≥0) =
      ⟨(t : ℝ), t.2.1⟩ := by
    apply Subtype.ext
    simp
  rw [hv] at h
  exact h.congr he.symm

#print axioms wiener_coordinate_incrementLaw

#print axioms wiener_coordinate_evalLaw

end BrownianWinding

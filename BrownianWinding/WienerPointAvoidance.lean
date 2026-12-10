import BrownianWinding.WienerOccupationWindows
import Mathlib.Tactic.FunProp

namespace BrownianWinding

open MeasureTheory Set

/-- Translate and rescale a Wiener path to start at `x` with duration `h`. -/
noncomputable def translatedMotion (h : ℝ) (x : ℂ) (w : PlanarPath) : PlanarPath :=
  ⟨fun t => x + (motionPath h w) t, by fun_prop⟩

theorem measurable_translatedMotion (h : ℝ) (x : ℂ) : Measurable (translatedMotion h x) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  change Measurable (fun w : PlanarPath => x + Real.sqrt h • w t)
  have hEval : Measurable (fun w : PlanarPath => w t) := ContinuousMap.measurable_eval t
  exact measurable_const.add (hEval.const_smul (Real.sqrt h))

/-- A translated and rescaled Wiener path avoids each point other than its start. -/
theorem translatedMotion_ae_avoids_point {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x y : ℂ} (hh : 0 < h) (hxy : x ≠ y) :
    ∀ᵐ w ∂μ, y ∉ pathTrace (translatedMotion h x w) := by
  let H := Real.sqrt h
  have hH : H ≠ 0 := (Real.sqrt_pos.2 hh).ne'
  have hY : H⁻¹ • (y - x) ≠ 0 := smul_ne_zero (inv_ne_zero hH) (sub_ne_zero.2 (Ne.symm hxy))
  filter_upwards [wiener_ae_avoids_fixed_point hμ hY] with w hw
  rintro ⟨t, ht⟩
  apply hw
  refine ⟨t, ?_⟩
  change x + H • w t = y at ht
  have ht' : H • w t = y - x := eq_sub_of_add_eq (by simpa only [add_comm] using ht)
  rw [← ht', smul_smul, inv_mul_cancel₀ hH, one_smul]

#print axioms translatedMotion_ae_avoids_point

end BrownianWinding

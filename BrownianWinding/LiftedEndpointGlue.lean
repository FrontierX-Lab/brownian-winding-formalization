import BrownianWinding.PathContinuity
import BrownianWinding.WienerLawTools
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- The time-normalized moving path of duration `h`, starting at `x`. -/
noncomputable def motionFrom (h : ℝ) (x : ℂ) (w : PlanarPath) : PlanarPath :=
  ⟨fun t => x + motionPath h w t, by fun_prop⟩

theorem measurable_motionFrom (h : ℝ) (x : ℂ) : Measurable (motionFrom h x) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  change Measurable (fun w : PlanarPath => x + Real.sqrt h • w t)
  exact measurable_const.add ((ContinuousMap.measurable_eval (Y := ℂ) t).const_smul (Real.sqrt h))

/-- The exact terminal observable used by `liftedEndpointLaw_eq_density`. -/
noncomputable def liftedMotionEndpoint (h : ℝ) (x y : ℂ) (w : PlanarPath) : ℝ × ℝ :=
  (‖motionFrom h x w 1 - y‖, angularIncrement (motionFrom h x w) y)

theorem measurable_liftedMotionEndpoint (h : ℝ) (x y : ℂ) :
    Measurable (liftedMotionEndpoint h x y) := by
  have hPath := measurable_motionFrom h x
  have hAtOne := (ContinuousMap.measurable_eval (Y := ℂ) 1).comp hPath
  have hy : Measurable (fun _ : PlanarPath => y) := measurable_const
  have hArg := measurable_angularIncrement_joint.comp (hPath.prodMk hy)
  exact ((hAtOne.sub measurable_const).norm).prodMk hArg

/-- A stochastic calculation on a genuine planar realization computes the
same endpoint law as a calculation on the canonical continuous path measure. -/
theorem liftedMotionEndpoint_map_realization {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → PlanarPath} (hT : Measurable T)
    {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (hRealization : IsPlanarWienerLaw (Measure.map T P)) (h : ℝ) (x y : ℂ) :
    Measure.map (liftedMotionEndpoint h x y) μ =
      Measure.map (liftedMotionEndpoint h x y ∘ T) P := by
  rw [planarWienerLaw_unique hμ hRealization,
    Measure.map_map (measurable_liftedMotionEndpoint h x y) hT]

/-- The angular coordinate on the cover is the ordinary endpoint phase plus
the integer winding on every sample avoiding the fixed point. -/
theorem ae_liftedMotionEndpoint_angular_decomposition {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (h : ℝ) (x y : ℂ)
    (hAvoid : ∀ᵐ w ∂μ, y ∉ pathTrace (motionFrom h x w)) :
    ∀ᵐ w ∂μ, (liftedMotionEndpoint h x y w).2 =
      Complex.arg ((motionFrom h x w 1 - y) / (x - y)) +
        2 * Real.pi * (chordClosedIndex (motionFrom h x w) y : ℝ) := by
  filter_upwards [hAvoid, hμ.startsAtZero] with w hw hw0
  have hz : motionFrom h x w 0 = x := by simp [motionFrom, motionPath, hw0]
  change angularIncrement (motionFrom h x w) y = _
  rw [angularIncrement_eq_arg_add_index _ _ hw, hz, mul_comm (chordClosedIndex (motionFrom h x w) y : ℝ)]

/-- Restrict a joint radius-angle measure to a radial set and forget its radius. -/
noncomputable def angularSlice (μ : Measure (ℝ × ℝ)) (S : Set ℝ) : Measure ℝ :=
  Measure.map Prod.snd (μ.restrict (Prod.fst ⁻¹' S))

theorem angularSlice_charFun (μ : Measure (ℝ × ℝ)) (S : Set ℝ) (ξ : ℝ) :
    charFun (angularSlice μ S) ξ =
      ∫ p : ℝ × ℝ in Prod.fst ⁻¹' S,
        Complex.exp ((ξ : ℂ) * (p.2 : ℂ) * Complex.I) ∂μ := by
  have hf : Measurable (fun θ : ℝ => Complex.exp ((ξ : ℂ) * (θ : ℂ) * Complex.I)) := by fun_prop
  rw [charFun_apply_real, angularSlice, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    <;> simp [Function.comp_def, Complex.ofReal_mul]

/-- Equality of the angular characteristic function on every radial Borel
slice determines the entire joint endpoint law. -/
theorem eq_of_angularSlice_charFun {μ ν : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ S : Set ℝ, MeasurableSet S → charFun (angularSlice μ S) = charFun (angularSlice ν S)) :
    μ = ν := by
  apply Measure.ext_prod
  intro S A hS hA
  letI : IsFiniteMeasure (angularSlice μ S) := by unfold angularSlice; infer_instance
  letI : IsFiniteMeasure (angularSlice ν S) := by unfold angularSlice; infer_instance
  have heq := Measure.ext_of_charFun (h S hS)
  have hVal (ρ : Measure (ℝ × ℝ)) : angularSlice ρ S A = ρ (S ×ˢ A) := by
    rw [angularSlice, Measure.map_apply measurable_snd hA, Measure.restrict_apply (hA.preimage measurable_snd)]
    congr 1
    ext p
    simp [and_comm]
  simpa only [hVal] using congrArg (fun m : Measure ℝ => m A) heq

end BrownianWinding

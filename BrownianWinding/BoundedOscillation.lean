import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- Hoeffding's lemma in the form specified by a two-point oscillation bound. -/
theorem subgaussian_centered_of_oscillation {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) (hf : Measurable f) (d : ℝ≥0)
    (hOsc : ∀ x y, |f x - f y| ≤ (d : ℝ)) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂P) ((d / 2) ^ 2) P := by
  let u : ℝ := sInf (range f)
  let w : Ω := Classical.choice inferInstance
  have hBdd : BddBelow (range f) := by
    use f w - (d : ℝ)
    rintro _ ⟨x, rfl⟩
    linarith only [(abs_le.mp (hOsc w x)).2]
  have hIcc (x : Ω) : f x ∈ Icc u (u + (d : ℝ)) := by
    constructor
    · exact csInf_le hBdd (mem_range_self x)
    · have h := le_csInf (range_nonempty f) (show f x - (d : ℝ) ∈ lowerBounds (range f) by
        rintro _ ⟨y, rfl⟩
        linarith only [(abs_le.mp (hOsc x y)).2])
      linarith
  have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := f) hf.aemeasurable (ae_of_all P hIcc)
  have hd : ‖(d : ℝ)‖₊ = d := NNReal.eq (Real.norm_of_nonneg d.2)
  rw [add_sub_cancel_left, hd] at h
  exact h

end BrownianWinding

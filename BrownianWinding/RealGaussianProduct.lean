import BrownianWinding.External.KolmogorovExtension.KolmogorovExtension
import Mathlib.Probability.BrownianMotion.Basic

namespace BrownianWinding

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The projective Gaussian law on all real-valued evaluations indexed
by nonnegative time. Continuous versions are constructed separately. -/
noncomputable def realGaussianProductLaw : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily

theorem isProjectiveLimit_realGaussianProductLaw :
    IsProjectiveLimit realGaussianProductLaw BrownianReal.projectiveFamily :=
  isProjectiveLimit_projectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure realGaussianProductLaw :=
  isProjectiveLimit_realGaussianProductLaw.isProbabilityMeasure

theorem isPreBrownianReal_realGaussianProductLaw :
    IsPreBrownianReal (fun t w => w t) realGaussianProductLaw := by
  constructor
  intro I
  exact ⟨I.measurable_restrict.aemeasurable, isProjectiveLimit_realGaussianProductLaw I⟩

#print axioms isPreBrownianReal_realGaussianProductLaw

end BrownianWinding

import BrownianWinding.DyadicFloorApproximation
import BrownianWinding.RealDyadicIncrementTails
import BrownianWinding.RealGaussianProduct

namespace BrownianWinding

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A real pre-Brownian process has almost surely a continuous uniform limit
of its dyadic floor samples on the unit interval. -/
theorem ae_exists_continuous_tendstoUniformly_realDyadicFloor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) :
    ∀ᵐ ω ∂P, ∃ u : unitInterval → ℝ, Continuous u ∧
      TendstoUniformly (dyadicFloorSample (fun t => X t ω)) u atTop := by
  filter_upwards [ae_dyadicAdjacentIncrements_le hX] with ω hω
  refine exists_continuous_tendstoUniformly_dyadicFloor (fun t => X t ω)
    (fun n => (7 / 8 : ℝ) ^ n) (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  filter_upwards [hω] with n hn
  intro i hi
  rw [dist_comm, Real.dist_eq]
  simpa only [dyadicSampleTime, realDyadicTime] using hn (⟨i, hi⟩ : Fin (2 ^ n))

theorem ae_exists_continuous_tendstoUniformly_realGaussianProduct :
    ∀ᵐ w ∂realGaussianProductLaw, ∃ u : unitInterval → ℝ, Continuous u ∧
      TendstoUniformly (dyadicFloorSample w) u atTop :=
  ae_exists_continuous_tendstoUniformly_realDyadicFloor isPreBrownianReal_realGaussianProductLaw

end BrownianWinding

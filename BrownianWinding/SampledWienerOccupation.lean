import BrownianWinding.MeshWindingEventually
import BrownianWinding.WienerSampledAngleTail
import BrownianWinding.MeshCore
import BrownianWinding.MeshGrid
import BrownianWinding.MeshOverlapHalf
import BrownianWinding.MeshOverlapScales
import BrownianWinding.MeshRangeIncrements
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import BrownianWinding.GaussianWalkKac
import BrownianWinding.GaussianWalkPotential
import BrownianWinding.MeshDisintegration
import BrownianWinding.BridgeKernel
import BrownianWinding.ConfinementGeneric

/-! Occupation estimates on equally spaced samples of a Wiener path. -/

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

/-- Formula (5.3) on exponential concentration of a Gaussian-walk occupation
functional, with an upper bound on its full potential. -/
theorem walkPotential_exponential_tail (T : ℕ) (f : ℂ → ℝ) (hf : Measurable f)
    (hfBound : ∀ z, 0 ≤ f z ∧ f z ≤ 1) {U : ℝ} (hU : 0 < U)
    (hPotential : ∀ x, walkPotential T f x ≤ U) (x : ℂ) (a : ℝ) (ha : 0 ≤ a) :
    gaussianWalkLaw T {v | 2 * U * a <
        ∑ j : Fin T, f (gaussianWalkPosition x v j.val)} ≤
      ENNReal.ofReal (2 * Real.exp (-a)) :=
  walkPotential_exponential_tail_verified T f hf hfBound hU hPotential x a

/-- Bounds for the two Gaussian walk potentials used in §5. -/
theorem gaussianWalk_potential_bounds :
    ∃ C > 0, ∀ (T : ℕ) (x y : ℂ) (b : ℝ), 1 ≤ b →
      walkPotential T ((Metric.closedBall y b).indicator (fun _ => 1)) x ≤
          C * b ^ 2 * Real.log ((T : ℝ) + 2) ∧
      walkPotential T (fun z => inverseSquareTest (z - y)) x ≤
          C * (Real.log ((T : ℝ) + 2)) ^ 2 :=
  gaussianWalk_potential_bounds_verified

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

/-- A closed-disk occupation test for the sampled Gaussian walk. -/
noncomputable def diskOccupationTest (y : ℂ) (r : ℝ) : ℂ → ℝ :=
  (Metric.closedBall y r).indicator (fun _ => 1)

theorem measurable_diskOccupationTest (y : ℂ) (r : ℝ) :
    Measurable (diskOccupationTest y r) :=
  measurable_const.indicator Metric.isClosed_closedBall.measurableSet

theorem diskOccupationTest_bounds (y : ℂ) (r : ℝ) (z : ℂ) :
    0 ≤ diskOccupationTest y r z ∧ diskOccupationTest y r z ≤ 1 := by
  classical
  by_cases hz : z ∈ Metric.closedBall y r <;> simp [diskOccupationTest, hz]

private noncomputable def normalizedSampledSteps {m : ℕ} (t : Fin (m + 1) → unitInterval)
    (h : ℝ) (w : PlanarPath) (i : Fin m) : ℂ :=
  (Real.sqrt h)⁻¹ • (w (t i.succ) - w (t i.castSucc))

private theorem measurable_normalizedSampledSteps {m : ℕ} (t : Fin (m + 1) → unitInterval)
    (h : ℝ) : Measurable (normalizedSampledSteps t h) := by
  apply Measurable.of_eval
  intro i
  exact ((ContinuousMap.measurable_eval (Y := ℂ) (t i.succ)).sub
    (ContinuousMap.measurable_eval (Y := ℂ) (t i.castSucc))).const_smul (Real.sqrt h)⁻¹

private theorem normalizedSampledSteps_map {m : ℕ} {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (t : Fin (m + 1) → unitInterval) (ht : Monotone t)
    {h : ℝ} (hh : 0 < h) (hstep : ∀ i : Fin m, (t i.succ : ℝ) - (t i.castSucc : ℝ) = h) :
    Measure.map (normalizedSampledSteps t h) μ = gaussianWalkLaw m := by
  have := hμ.probability
  let c : ℝ := (Real.sqrt h)⁻¹
  let I (i : Fin m) (w : PlanarPath) := w (t i.succ) - w (t i.castSucc)
  have hI : iIndepFun I μ := hμ.indepIncrements m t ht
  have hc : Measurable (fun z : ℂ => c • z) :=
    (measurable_id : Measurable (id : ℂ → ℂ)).const_smul c
  have hInd : iIndepFun (fun i w => normalizedSampledSteps t h w i) μ :=
    hI.comp (fun _ z => c • z) (fun _ => hc)
  have hLaw (i : Fin m) : HasLaw (fun w => normalizedSampledSteps t h w i) (gaussianIncrement 1) μ := by
    refine ⟨((measurable_pi_apply i).comp (measurable_normalizedSampledSteps t h)).aemeasurable, ?_⟩
    have hlt : t i.castSucc < t i.succ := by
      change (t i.castSucc : ℝ) < (t i.succ : ℝ)
      exact sub_pos.mp ((hstep i).symm ▸ hh)
    simpa only [normalizedSampledSteps, hstep i] using wiener_scaled_increment_map_eq hμ hlt
  exact (hInd.hasLaw_pi hLaw).map_eq

private theorem gaussianWalkPosition_normalizedSampledSteps {m : ℕ}
    (t : Fin (m + 1) → unitInterval) (h : ℝ) (w : PlanarPath) (hw : w (t 0) = 0)
    (j : Fin (m + 1)) :
    gaussianWalkPosition 0 (normalizedSampledSteps t h w) j.val = (Real.sqrt h)⁻¹ • w (t j) := by
  classical
  by_cases hj : j = 0
  · subst j
    simp [gaussianWalkPosition, hw]
  have hfilter : (Finset.univ.filter fun i : Fin m => i.val < j.val) = Finset.Iic (j.pred hj) := by
    ext i
    have hj' : (j.pred hj).val + 1 = j.val := congrArg Fin.val (Fin.succ_pred j hj)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    omega
  rw [gaussianWalkPosition, zero_add, ← Finset.sum_filter, hfilter]
  simp only [normalizedSampledSteps, ← Finset.smul_sum]
  rw [Fin.sum_Iic_sub (j.pred hj) (fun i => w (t i)), Fin.succ_pred, hw, sub_zero]

private theorem diskOccupationTest_scale {h : ℝ} (hh : 0 < h) (y z : ℂ) (r : ℝ) :
    diskOccupationTest y (r * Real.sqrt h) z =
      diskOccupationTest ((Real.sqrt h)⁻¹ • y) r ((Real.sqrt h)⁻¹ • z) := by
  classical
  let c := (Real.sqrt h)⁻¹
  have hh' := Real.sqrt_pos.2 hh
  have hc : 0 < c := inv_pos.mpr hh'
  have hcr : c * (r * Real.sqrt h) = r := by
    dsimp [c]
    field_simp [hh'.ne']
  have hball : z ∈ Metric.closedBall y (r * Real.sqrt h) ↔ c • z ∈ Metric.closedBall (c • y) r := by
    simp only [Metric.mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    calc
      _ ↔ c * ‖z - y‖ ≤ c * (r * Real.sqrt h) := (mul_le_mul_iff_right₀ hc).symm
      _ ↔ _ := by rw [hcr]
  simp only [diskOccupationTest, Set.indicator, hball, c]

/-- Apply the canonical Gaussian-walk Kac bound to the actual, equally spaced
Wiener observations, with no assumption on the location of the disk. -/
theorem sampledWiener_disk_tail {m : ℕ} {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (t : Fin (m + 1) → unitInterval) (ht : Monotone t) (ht0 : t 0 = 0)
    {h : ℝ} (hh : 0 < h) (hstep : ∀ i : Fin m, (t i.succ : ℝ) - (t i.castSucc : ℝ) = h)
    (y : ℂ) (r U a : ℝ) (hU : 0 < U) (ha : 0 ≤ a)
    (hPot : ∀ x, walkPotential m (diskOccupationTest ((Real.sqrt h)⁻¹ • y) r) x ≤ U) :
    μ {w | 2 * U * a < leftEndpointSum (diskOccupationTest y (r * Real.sqrt h))
      (fun i => w (t i))} ≤ ENNReal.ofReal (2 * Real.exp (-a)) := by
  let X := normalizedSampledSteps t h
  let f := diskOccupationTest ((Real.sqrt h)⁻¹ • y) r
  let A : Set (Fin m → ℂ) := {v | 2 * U * a < ∑ i : Fin m, f (gaussianWalkPosition 0 v i.val)}
  let B : Set PlanarPath := {w | 2 * U * a < leftEndpointSum
    (diskOccupationTest y (r * Real.sqrt h)) (fun i => w (t i))}
  have hX : Measurable X := measurable_normalizedSampledSteps t h
  have hf : Measurable f := measurable_diskOccupationTest _ _
  have hObs (j : ℕ) : Measurable (fun v : Fin m → ℂ => gaussianWalkPosition 0 v j) := by
    classical
    unfold gaussianWalkPosition
    refine measurable_const.add (Finset.measurable_fun_sum _ fun i _ => ?_)
    by_cases hi : i.val < j
    · simpa only [if_pos hi] using (measurable_pi_apply i)
    · simpa only [if_neg hi] using (measurable_const : Measurable fun _ : Fin m → ℂ => (0 : ℂ))
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun i _ => hf.comp (hObs i.val))
  have hEq : B =ᵐ[μ] X ⁻¹' A := by
    filter_upwards [hμ.startsAtZero] with w hw
    have hw0 : w (t 0) = 0 := by simpa only [ht0] using hw
    have hSum : leftEndpointSum (diskOccupationTest y (r * Real.sqrt h)) (fun i => w (t i)) =
        ∑ i : Fin m, f (gaussianWalkPosition 0 (X w) i.val) := by
      unfold leftEndpointSum
      refine Finset.sum_congr rfl fun i _ => ?_
      change diskOccupationTest y (r * Real.sqrt h) (w (t i.castSucc)) =
        f (gaussianWalkPosition 0 (X w) i.castSucc.val)
      rw [gaussianWalkPosition_normalizedSampledSteps t h w hw0 i.castSucc]
      exact diskOccupationTest_scale hh y (w (t i.castSucc)) r
    change (2 * U * a < _) = (2 * U * a < _)
    rw [hSum]
  change μ B ≤ _
  rw [measure_congr hEq, ← Measure.map_apply hX hA, normalizedSampledSteps_map hμ t ht hh hstep]
  exact walkPotential_exponential_tail m f hf (diskOccupationTest_bounds _ _) hU hPot 0 a ha

/-- The bounded test occupation tail on actual equally spaced Wiener samples. -/
theorem sampledWiener_rescaled_test_tail {m : ℕ} {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (t : Fin (m + 1) → unitInterval) (ht : Monotone t) (ht0 : t 0 = 0)
    {h : ℝ} (hh : 0 < h) (hstep : ∀ i : Fin m, (t i.succ : ℝ) - (t i.castSucc : ℝ) = h)
    (f : ℂ → ℝ) (hf : Measurable f) (hf01 : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (U a : ℝ) (hU : 0 < U) (ha : 0 ≤ a) (hPot : ∀ x, walkPotential m f x ≤ U) :
    μ {w | 2 * U * a < leftEndpointSum (fun z => f ((Real.sqrt h)⁻¹ • z))
      (fun i => w (t i))} ≤ ENNReal.ofReal (2 * Real.exp (-a)) := by
  let X := normalizedSampledSteps t h
  let A : Set (Fin m → ℂ) := {v | 2 * U * a < ∑ i : Fin m, f (gaussianWalkPosition 0 v i.val)}
  let B : Set PlanarPath := {w | 2 * U * a < leftEndpointSum
    (fun z => f ((Real.sqrt h)⁻¹ • z)) (fun i => w (t i))}
  have hX : Measurable X := measurable_normalizedSampledSteps t h
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun i _ => hf.comp (measurable_gaussianWalkPosition 0 i.val))
  have hEq : B =ᵐ[μ] X ⁻¹' A := by
    filter_upwards [hμ.startsAtZero] with w hw
    have hw0 : w (t 0) = 0 := by simpa only [ht0] using hw
    have hSum : leftEndpointSum (fun z => f ((Real.sqrt h)⁻¹ • z)) (fun i => w (t i)) =
        ∑ i : Fin m, f (gaussianWalkPosition 0 (X w) i.val) := by
      unfold leftEndpointSum
      refine Finset.sum_congr rfl fun i _ => ?_
      change f ((Real.sqrt h)⁻¹ • w (t i.castSucc)) = f (gaussianWalkPosition 0 (X w) i.castSucc.val)
      rw [gaussianWalkPosition_normalizedSampledSteps t h w hw0 i.castSucc]
    change (2 * U * a < _) = (2 * U * a < _)
    rw [hSum]
  change μ B ≤ _
  rw [measure_congr hEq, ← Measure.map_apply hX hA, normalizedSampledSteps_map hμ t ht hh hstep]
  exact walkPotential_exponential_tail m f hf hf01 hU hPot 0 a ha

end BrownianWinding

import BrownianWinding.RealDyadicFloorLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace BrownianWinding

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

def wienerUnitTime (t : unitInterval) : ℝ≥0 := ⟨t, t.property.1⟩

private noncomputable def dyadicRadius (n : ℕ) : ℝ := (7 / 8 : ℝ) ^ n

private def adjacentBound (n : ℕ) (w : ℝ≥0 → ℝ) : Prop :=
  ∀ i : Fin (2 ^ n), |w (realDyadicTime n i.val.succ) - w (realDyadicTime n i)| ≤ dyadicRadius n

private def goodSamples : Set (ℝ≥0 → ℝ) :=
  {w | ∀ᶠ n in atTop, adjacentBound n w}

private theorem measurableSet_adjacentBound (n : ℕ) :
    MeasurableSet {w : ℝ≥0 → ℝ | adjacentBound n w} := by
  have hf (i : Fin (2 ^ n)) :
      Measurable fun w : ℝ≥0 → ℝ => |w (realDyadicTime n i.val.succ) - w (realDyadicTime n i)| := by
    have hA : Measurable (fun w : ℝ≥0 → ℝ => w (realDyadicTime n i.val.succ)) :=
      measurable_pi_apply _
    have hB : Measurable (fun w : ℝ≥0 → ℝ => w (realDyadicTime n i)) :=
      measurable_pi_apply _
    have hSub : Measurable (fun w : ℝ≥0 → ℝ =>
      w (realDyadicTime n i.val.succ) - w (realDyadicTime n i)) := hA.sub hB
    exact continuous_abs.measurable.comp hSub
  simpa only [adjacentBound, ← Set.ofPred_forall] using
    (MeasurableSet.iInter fun i => measurableSet_le (hf i) measurable_const)

private theorem measurableSet_goodSamples : MeasurableSet goodSamples := by
  have h : goodSamples = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {w | adjacentBound n w} := by
    ext w
    simpa [goodSamples, mem_iUnion, mem_iInter] using
      (eventually_atTop : (∀ᶠ n in atTop, adjacentBound n w) ↔
        ∃ N : ℕ, ∀ n ≥ N, adjacentBound n w)
  rw [h]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_adjacentBound n

private theorem ae_goodSamples : ∀ᵐ w ∂realGaussianProductLaw, w ∈ goodSamples :=
  ae_dyadicAdjacentIncrements_le isPreBrownianReal_realGaussianProductLaw

private theorem goodSamples_exists_limit {w : ℝ≥0 → ℝ} (hw : w ∈ goodSamples) :
    ∃ u : unitInterval → ℝ, Continuous u ∧ TendstoUniformly (dyadicFloorSample w) u atTop := by
  refine exists_continuous_tendstoUniformly_dyadicFloor w dyadicRadius
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  change ∀ᶠ n in atTop, adjacentBound n w at hw
  filter_upwards [hw] with n hn
  intro i hi
  rw [dist_comm, Real.dist_eq]
  simpa only [dyadicSampleTime, realDyadicTime] using hn (⟨i, hi⟩ : Fin (2 ^ n))

/-- The continuous unit-time realization, chosen from the dyadic limits on
the measurable full-measure set of good samples. -/
noncomputable def realWienerPath (w : ℝ≥0 → ℝ) : C(unitInterval, ℝ) := by
  classical
  exact if hw : w ∈ goodSamples then
    ⟨(goodSamples_exists_limit hw).choose, (goodSamples_exists_limit hw).choose_spec.1⟩
  else 0

private theorem tendstoUniformly_realWienerPath {w : ℝ≥0 → ℝ} (hw : w ∈ goodSamples) :
    TendstoUniformly (dyadicFloorSample w) (realWienerPath w) atTop := by
  classical
  simpa only [realWienerPath, dif_pos hw, ContinuousMap.coe_mk] using
    (goodSamples_exists_limit hw).choose_spec.2

theorem measurable_realWienerPath : Measurable realWienerPath := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  let f (n : ℕ) (w : ℝ≥0 → ℝ) := goodSamples.indicator (fun v => dyadicFloorSample v n t) w
  have hf (n : ℕ) : Measurable (f n) :=
    (measurable_pi_apply (dyadicSampleTime n (dyadicFloorIndex n t))).indicator measurableSet_goodSamples
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 fun w => ?_)
  classical
  by_cases hw : w ∈ goodSamples
  · simpa only [f, indicator_of_mem hw] using (tendstoUniformly_realWienerPath hw).tendsto_at t
  · simpa only [f, indicator_of_notMem hw, realWienerPath, dif_neg hw, ContinuousMap.zero_apply]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

private theorem ae_tendsto_dyadicFloor_eval (t : unitInterval) :
    ∀ᵐ w ∂realGaussianProductLaw,
      Tendsto (fun n => dyadicFloorSample w n t) atTop (𝓝 (w (wienerUnitTime t))) := by
  let P := realGaussianProductLaw
  let θ : ℝ := (1 / 2 : ℝ) ^ 2 / (7 / 8 : ℝ) ^ 4
  let E (n : ℕ) : Set (ℝ≥0 → ℝ) :=
    {w | dyadicRadius n < |dyadicFloorSample w n t - w (wienerUnitTime t)|}
  have ht (n : ℕ) :
      (nndist (dyadicSampleTime n (dyadicFloorIndex n t) : ℝ) (wienerUnitTime t : ℝ) : ℝ) ≤
      1 / (2 : ℝ) ^ n := by
    rw [← dist_nndist, dist_comm, Real.dist_eq]
    have h := dyadicFloorSampleTime_error n t
    change |(t : ℝ) - (dyadicSampleTime n (dyadicFloorIndex n t) : ℝ)| ≤ _
    rw [abs_of_nonneg h.1]
    exact h.2.le
  have hBound (n : ℕ) : P (E n) ≤ ENNReal.ofReal (16 * θ ^ n) := by
    have h := realGaussian_abs_tail_bound
      (isPreBrownianReal_realGaussianProductLaw.hasLaw_sub
        (dyadicSampleTime n (dyadicFloorIndex n t)) (wienerUnitTime t))
      (d := 1 / (2 : ℝ) ^ n) (a := dyadicRadius n) (by positivity)
      (by unfold dyadicRadius; positivity) (ht n)
    refine h.trans_eq ?_
    congr 1
    unfold dyadicRadius θ
    have hHalf : (((1 / 2 : ℝ) ^ 2) ^ n) = (1 / (2 : ℝ) ^ n) ^ 2 := by
      calc
        _ = ((1 / 2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
        _ = _ := by rw [div_pow, one_pow]
    have hTest : (((7 / 8 : ℝ) ^ 4) ^ n) = ((7 / 8 : ℝ) ^ n) ^ 4 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 4 n]
    have hDiv : (((1 / 2 : ℝ) ^ 2 / (7 / 8 : ℝ) ^ 4) ^ n) =
        (((1 / 2 : ℝ) ^ 2) ^ n) / (((7 / 8 : ℝ) ^ 4) ^ n) := div_pow _ _ _
    rw [hDiv, ← hHalf, ← hTest]
    ring
  have hsum : (∑' n, P (E n)) ≠ ∞ := by
    have hθ := (summable_geometric_of_lt_one (r := θ) (by norm_num [θ])
      (by norm_num [θ])).mul_left 16
    exact ne_top_of_le_ne_top hθ.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hBound)
  filter_upwards [ae_eventually_notMem hsum] with w hw
  have hRadius : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hRadius)
  filter_upwards [hw] with n hn
  change ¬ dyadicRadius n < |dyadicFloorSample w n t - w (wienerUnitTime t)| at hn
  simpa only [Real.dist_eq] using (le_of_not_gt hn)

/-- Every fixed evaluation of the continuous version agrees almost surely
with the corresponding coordinate of the original Gaussian product law. -/
theorem realWienerPath_eval_ae_eq (t : unitInterval) :
    (fun w => realWienerPath w t) =ᵐ[realGaussianProductLaw] fun w => w (wienerUnitTime t) := by
  filter_upwards [ae_goodSamples, ae_tendsto_dyadicFloor_eval t] with w hw hEval
  exact tendsto_nhds_unique ((tendstoUniformly_realWienerPath hw).tendsto_at t) hEval

#print axioms measurable_realWienerPath
#print axioms realWienerPath_eval_ae_eq

end BrownianWinding

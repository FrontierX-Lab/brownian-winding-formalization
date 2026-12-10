import BrownianWinding.GaussianWalkCore
import BrownianWinding.EndpointIndependence
import BrownianWinding.GaussianHeatDensity
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

theorem gaussianWalkLaw_isProbabilityMeasure (T : ℕ) : IsProbabilityMeasure (gaussianWalkLaw T) := by
  unfold gaussianWalkLaw
  have := gaussianIncrement_isGaussian 1
  infer_instance

theorem measurable_gaussianWalkPosition {T : ℕ} (x : ℂ) (j : ℕ) :
    Measurable (fun v => gaussianWalkPosition (T := T) x v j) := by
  unfold gaussianWalkPosition
  exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ => by
    by_cases hi : i.val < j
    · simpa only [if_pos hi] using (measurable_pi_apply i)
    · simpa only [if_neg hi] using (measurable_const : Measurable fun _ : Fin T → ℂ => (0 : ℂ)))

private theorem charFunDual_real_eq (P : Measure ℝ) (L : StrongDual ℝ ℝ) :
    charFunDual P L = charFun P (L 1) := by
  rw [charFunDual_apply, charFun_apply_real]
  congr 1
  funext x
  have hx : L x = x * L 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul L x (1 : ℝ)
  rw [hx]
  push_cast
  ring_nf

/-- The dual characteristic function of the planar Gaussian, in the two
coordinate directions of the standard real basis of the complex plane. -/
theorem charFunDual_gaussianIncrement (v : ℝ≥0) (L : StrongDual ℝ ℂ) :
    charFunDual (gaussianIncrement v) L =
      Complex.exp (-(v : ℂ) * ((L 1 : ℂ) ^ 2 + (L Complex.I : ℂ) ^ 2) / 2) := by
  let A : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  let γ : Measure ℝ := gaussianReal 0 v
  have hmap : gaussianIncrement v = (γ.prod γ).map A := by
    unfold gaussianIncrement γ
    congr 1
    funext p
    exact (Complex.equivRealProdCLM_symm_apply p).symm
  have hleft : A ((ContinuousLinearMap.inl ℝ ℝ ℝ) (1 : ℝ)) = 1 := by
    norm_num [A, Complex.equivRealProdCLM_symm_apply]
  have hright : A ((ContinuousLinearMap.inr ℝ ℝ ℝ) (1 : ℝ)) = Complex.I := by
    norm_num [A, Complex.equivRealProdCLM_symm_apply]
  rw [hmap, charFunDual_map, charFunDual_prod, charFunDual_real_eq, charFunDual_real_eq]
  simp only [ContinuousLinearMap.comp_apply, hleft, hright, γ, charFun_gaussianReal,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The displacement through the first `j` steps has covariance `j I₂`,
including the degenerate initial time. -/
theorem gaussianWalk_displacement_law {T : ℕ} (j : Fin T) :
    Measure.map (fun v => gaussianWalkPosition (T := T) 0 v j.val)
      (gaussianWalkLaw T) = gaussianIncrement (j.val : ℝ≥0) := by
  let μ (_i : Fin T) : Measure ℂ := gaussianIncrement 1
  have hGaussian := gaussianIncrement_isGaussian 1
  have hμ : ∀ i : Fin T, IsProbabilityMeasure (μ i) :=
    fun _ => inferInstanceAs (IsProbabilityMeasure (gaussianIncrement 1))
  haveI : IsProbabilityMeasure (gaussianWalkLaw T) := gaussianWalkLaw_isProbabilityMeasure T
  haveI : IsFiniteMeasure (gaussianIncrement (j.val : ℝ≥0)) := by
    have := gaussianIncrement_isGaussian (j.val : ℝ≥0)
    infer_instance
  let X (i : Fin T) (v : Fin T → ℂ) := v i
  have hX : iIndepFun X (Measure.pi μ) :=
    @iIndepFun_pi (Fin T) _ (fun _ => ℂ) _ μ hμ (fun _ => ℂ) _
      (fun _ => id) (fun _ => aemeasurable_id)
  have hXm (i : Fin T) : Measurable (X i) := measurable_pi_apply i
  have hsum : (fun v => gaussianWalkPosition (T := T) 0 v j.val) =
      fun v => ∑ i ∈ Finset.Iio j, X i v := by
    funext v
    simp only [gaussianWalkPosition, zero_add, ← Finset.sum_filter]
    have hs : Finset.univ.filter (fun i : Fin T => i.val < j.val) = Finset.Iio j := by
      ext i
      rw [Finset.mem_filter, Finset.mem_Iio, and_iff_right (Finset.mem_univ i)]
      rfl
    rw [hs]
  let s := Finset.Iio j
  have hs : s.card = j.val := Fin.card_Iio j
  have hEval (i : Fin T) : Measure.map (X i) (Measure.pi μ) = gaussianIncrement 1 :=
    (@measurePreserving_eval (Fin T) (fun _ => ℂ) _ _ μ hμ i).map_eq
  apply Measure.ext_of_charFunDual
  funext L
  change charFunDual (Measure.map _ (Measure.pi μ)) L = _
  rw [hsum]
  rw [(hX.restrict s).charFunDual_map_fun_finsetSum_eq_prod
    (fun i _ => (hXm i).aemeasurable)]
  simp only [Finset.prod_apply, hEval, Finset.prod_const, hs, charFunDual_gaussianIncrement,
    NNReal.coe_one, Complex.ofReal_one, neg_mul, one_mul]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A walk started at `x` has the shifted planar heat kernel at positive times. -/
theorem gaussianWalk_position_density {T : ℕ} (j : Fin T) (hj : 0 < j.val) (x : ℂ) :
    Measure.map (fun v => gaussianWalkPosition (T := T) x v j.val)
      (gaussianWalkLaw T) = (volume : Measure ℂ).withDensity (fun y =>
        ENNReal.ofReal (planarGaussianDensity (j.val : ℝ≥0) x y)) := by
  have hmeas : Measurable (fun v => gaussianWalkPosition (T := T) 0 v j.val) := by
    exact measurable_gaussianWalkPosition (T := T) 0 j.val
  have hj' : (j.val : ℝ≥0) ≠ 0 := by exact_mod_cast hj.ne'
  have hTrans : Measurable (fun y : ℂ => x + y) := measurable_const.add measurable_id
  rw [← translated_gaussianIncrement_density _ hj' x, ← gaussianWalk_displacement_law j,
    Measure.map_map hTrans hmeas]
  congr 1
  funext v
  simp [Function.comp_def, gaussianWalkPosition]

#print axioms gaussianWalk_displacement_law
#print axioms gaussianWalk_position_density

end BrownianWinding

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-- If the second coordinate is independent of the first, conditioning a joint test
on the first coordinate keeps the first value and integrates the second against its law. -/
theorem condExp_joint_test_of_indep {Ω A D E : Type*}
    [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A] [MeasurableSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {state : Ω → A} {step : Ω → D}
    (hState : Measurable state) (hStep : Measurable step) (hInd : IndepFun state step P)
    (g : A × D → E) (hg : StronglyMeasurable g)
    (hInt : Integrable g ((P.map state).prod (P.map step))) :
    P[fun ω => g (state ω, step ω) | mA.comap state] =ᵐ[P]
      fun ω => ∫ d, g (state ω, d) ∂P.map step := by
  let ρ := P.map state
  let ν := P.map step
  let joint (ω : Ω) := (state ω, step ω)
  let avg (a : A) := ∫ d, g (a, d) ∂ν
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hState.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hStep.aemeasurable).2 inferInstance
  have hJointMeas : Measurable joint := hState.prodMk hStep
  have hJointLaw : P.map joint = ρ.prod ν :=
    hInd.map_prod_eq_prod_map_map hState.aemeasurable hStep.aemeasurable
  have hAvg : StronglyMeasurable avg := hg.integral_prod_right'
  have hAvgInt : Integrable avg ρ := hInt.integral_prod_left
  have hInput : Integrable (fun ω => g (joint ω)) P :=
    (integrable_map_measure hg.aestronglyMeasurable hJointMeas.aemeasurable).1
      (hJointLaw.symm ▸ hInt)
  have hOutput : Integrable (fun ω => avg (state ω)) P :=
    (integrable_map_measure hAvg.aestronglyMeasurable hState.aemeasurable).1 hAvgInt
  refine (ae_eq_condExp_of_forall_setIntegral_eq hState.comap_le hInput
    (fun _ _ _ => hOutput.integrableOn) ?_ ?_).symm
  · rintro s ⟨T, hT, rfl⟩ _
    have hPreimage : joint ⁻¹' (T ×ˢ (univ : Set D)) = state ⁻¹' T := by
      ext ω
      simp [joint]
    calc
      (∫ ω in state ⁻¹' T, avg (state ω) ∂P) = ∫ a in T, avg a ∂ρ :=
        (setIntegral_map hT hAvg.aestronglyMeasurable hState.aemeasurable).symm
      _ = ∫ p in T ×ˢ (univ : Set D), g p ∂ρ.prod ν := by
        simpa only [avg, Measure.restrict_univ] using
          (setIntegral_prod (μ := ρ) (ν := ν) g
            (s := T) (t := (univ : Set D)) hInt.integrableOn).symm
      _ = ∫ ω in state ⁻¹' T, g (joint ω) ∂P := by
        rw [← hJointLaw, setIntegral_map (hT.prod MeasurableSet.univ)
          hg.aestronglyMeasurable hJointMeas.aemeasurable, hPreimage]
  · exact (hAvg.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- Summing conditional bounds for grid increments bounds the change in expectation. -/
theorem norm_integral_grid_change_le_sum {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ)
    (m : ℕ → MeasurableSpace Ω) (F : ℕ → Ω → E) (C : ℕ → ℝ)
    (hm : ∀ j < N, m j ≤ mΩ) (hF : ∀ j ≤ N, Integrable (F j) P)
    (hStep : ∀ j < N, ∀ᵐ ω ∂P,
      ‖(P[fun q => F (j + 1) q - F j q | m j]) ω‖ ≤ C j) :
    ‖(∫ ω, F N ω ∂P) - ∫ ω, F 0 ω ∂P‖ ≤ ∑ j ∈ Finset.range N, C j := by
  let f (j : ℕ) := ∫ ω, F j ω ∂P
  have hOne (j : ℕ) (hj : j < N) : ‖f (j + 1) - f j‖ ≤ C j := by
    let G := P[fun ω => F (j + 1) ω - F j ω | m j]
    have hEq : f (j + 1) - f j = ∫ ω, G ω ∂P := by
      dsimp [f, G]
      rw [integral_condExp (hm j hj), integral_sub (hF (j + 1) (Nat.succ_le_of_lt hj)) (hF j hj.le)]
    rw [hEq]
    calc
      ‖∫ ω, G ω ∂P‖ ≤ ∫ ω, ‖G ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, C j ∂P := integral_mono_ae integrable_condExp.norm (integrable_const _) (hStep j hj)
      _ = _ := by simp
  have hSum : ∀ n ≤ N, ‖f n - f 0‖ ≤ ∑ j ∈ Finset.range n, C j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hn' : n < N := Nat.lt_of_succ_le hn
      rw [Finset.sum_range_succ, ← sub_add_sub_cancel (f (n + 1)) (f n) (f 0)]
      exact (norm_add_le _ _).trans (by
        simpa only [add_comm] using add_le_add (hOne n hn') (ih hn'.le))
  exact hSum N le_rfl

#print axioms condExp_joint_test_of_indep
#print axioms norm_integral_grid_change_le_sum

end BrownianWinding

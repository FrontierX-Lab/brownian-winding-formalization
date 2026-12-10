import BrownianWinding.Paths
import BrownianWinding.RealWienerOnUnitInterval
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

namespace BrownianWinding

open MeasureTheory ProbabilityTheory
open scoped NNReal

private def pairToComplex (z : ℝ × ℝ) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

private theorem continuous_pairToComplex : Continuous pairToComplex := by
  unfold pairToComplex
  fun_prop

private theorem prod_indepFun_components {Ω α ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → α} (hM : ∀ i, Measurable (X i)) (hI : iIndepFun X P) :
    iIndepFun (fun i (z : Ω × Ω) => (X i z.1, X i z.2)) (P.prod P) := by
  let T (w : Ω) := fun i => X i w
  let Q (i : ι) := P.map (X i)
  let e := MeasurableEquiv.arrowProdEquivProdArrow α α ι
  have hT : Measurable T := Measurable.of_eval hM
  letI (i : ι) : IsProbabilityMeasure (Q i) :=
    (Measure.isProbabilityMeasure_map_iff (hM i).aemeasurable).2 inferInstance
  have hProd : (P.prod P).map (Prod.map T T) = (Measure.pi Q).prod (Measure.pi Q) := by
    rw [← Measure.map_prod_map P P hT hT, hI.map_fun_eq_pi_map (fun i => (hM i).aemeasurable)]
  have hE : MeasurePreserving e (Measure.pi (fun i => (Q i).prod (Q i)))
      ((Measure.pi Q).prod (Measure.pi Q)) :=
    measurePreserving_arrowProdEquivProdArrow α α ι Q Q
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    (((hM i).comp measurable_fst).prodMk ((hM i).comp measurable_snd)).aemeasurable)).2 ?_
  change (P.prod P).map (e.symm ∘ Prod.map T T) =
    Measure.pi (fun i => (P.prod P).map (Prod.map (X i) (X i)))
  rw [← Measure.map_map e.symm.measurable (hT.prodMap hT), hProd, hE.symm.map_eq]
  congr 1
  funext i
  exact Measure.map_prod_map P P (hM i) (hM i)

section TwoCoordinates
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Combine two real continuous unit-interval paths as the two coordinates. -/
def combineRealWienerPaths (W : Ω → C(unitInterval, ℝ)) (z : Ω × Ω) : PlanarPath :=
  ⟨fun t => pairToComplex (W z.1 t, W z.2 t),
    continuous_pairToComplex.comp ((W z.1).continuous.prodMk (W z.2).continuous)⟩

private theorem combineRealWienerPaths_measurable {W : Ω → C(unitInterval, ℝ)}
    (hW : Measurable W) : Measurable (combineRealWienerPaths W) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  change Measurable (fun z : Ω × Ω => pairToComplex (W z.1 t, W z.2 t))
  exact continuous_pairToComplex.measurable.comp
    ((((ContinuousMap.measurable_eval t).comp hW).comp measurable_fst).prodMk
      (((ContinuousMap.measurable_eval t).comp hW).comp measurable_snd))

/-- A measurable continuous version on the unit interval suffices to push
two copies of a real pre-Brownian law to the project's planar Wiener law. -/
theorem isPlanarWienerLaw_of_continuousVersion {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P)
    {W : Ω → C(unitInterval, ℝ)} (hW : Measurable W)
    (hVersion : ∀ t, (fun w => W w t) =ᵐ[P] X (wienerUnitTime t)) :
    IsPlanarWienerLaw (Measure.map (combineRealWienerPaths W) (P.prod P)) := by
  letI : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  let T := combineRealWienerPaths W
  let μ := Measure.map T (P.prod P)
  have hT : Measurable T := combineRealWienerPaths_measurable hW
  haveI : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hWeval (t : unitInterval) : Measurable (fun w => W w t) :=
    (ContinuousMap.measurable_eval t).comp hW
  have hD (s t : unitInterval) :
      (fun w => W w t - W w s) =ᵐ[P] fun w => X (wienerUnitTime t) w - X (wienerUnitTime s) w :=
    (hVersion t).sub (hVersion s)
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · apply (ae_map_iff hT.aemeasurable (measurableSet_eq_fun
      (ContinuousMap.measurable_eval 0) measurable_const)).2
    have hXzero : ∀ᵐ w ∂P, W w 0 = 0 := by
      filter_upwards [hVersion 0, hX.eval_zero_ae_eq_zero] with w h₁ h₂
      have hZero : wienerUnitTime (0 : unitInterval) = 0 := Subtype.ext rfl
      rw [hZero] at h₁
      exact h₁.trans h₂
    have hPair : ∀ᵐ z : Ω × Ω ∂P.prod P, W z.1 0 = 0 ∧ W z.2 0 = 0 := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun ((hWeval 0).comp measurable_fst)
        measurable_const).inter (measurableSet_eq_fun ((hWeval 0).comp measurable_snd)
          measurable_const))).2
      filter_upwards [hXzero] with w hw
      filter_upwards [hXzero] with z hz
      exact ⟨hw, hz⟩
    filter_upwards [hPair] with z hz
    simp [T, combineRealWienerPaths, pairToComplex, hz.1, hz.2]
  · intro n t ht
    let τ (i : Fin (n + 1)) := wienerUnitTime (t i)
    have hτ : Monotone τ := fun _ _ h => ht h
    let F (i : Fin n) (w : Ω) := W w (t i.succ) - W w (t i.castSucc)
    have hF (i : Fin n) : Measurable (F i) := (hWeval _).sub (hWeval _)
    have hInd : iIndepFun F P := (hX.hasIndepIncrements n τ hτ).congr
      (fun i => (hD (t i.castSucc) (t i.succ)).symm)
    have hC := (prod_indepFun_components hF hInd).comp (fun _ => pairToComplex)
      (fun _ => continuous_pairToComplex.measurable)
    let G (i : Fin n) (w : PlanarPath) := w (t i.succ) - w (t i.castSucc)
    have hG (i : Fin n) : Measurable (G i) :=
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
    have hGT : iIndepFun (fun i => G i ∘ T) (P.prod P) := by
      convert hC using 1
      ext i z
      simp only [G, T, F, combineRealWienerPaths, ContinuousMap.coe_mk,
        Function.comp_apply, pairToComplex, Complex.ofReal_sub]
      ring
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hG i).aemeasurable)).2
    change (Measure.map T (P.prod P)).map (fun w i => G i w) = _
    rw [Measure.map_map (Measurable.of_eval hG) hT]
    change (P.prod P).map (fun z i => (G i ∘ T) z) = _
    rw [hGT.map_fun_eq_pi_map (fun i => ((hG i).comp hT).aemeasurable)]
    congr 1
    funext i
    exact (Measure.map_map (hG i) hT).symm
  · intro s t hst
    let F (w : Ω) := W w t - W w s
    let v : ℝ≥0 := ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hst⟩
    have hF : Measurable F := (hWeval t).sub (hWeval s)
    have hLaw : P.map F = gaussianReal 0 v := by
      change P.map (fun w => W w t - W w s) = gaussianReal 0 v
      rw [Measure.map_congr (hD s t)]
      have h := (hX.hasLaw_sub (wienerUnitTime t) (wienerUnitTime s)).map_eq
      have hv : nndist (t : ℝ) (s : ℝ) = v := by
        apply Subtype.ext
        change (nndist (t : ℝ) (s : ℝ) : ℝ) = (t : ℝ) - (s : ℝ)
        have hstR : (s : ℝ) ≤ (t : ℝ) := hst
        rw [← dist_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hstR)]
      change P.map (fun w => X (wienerUnitTime t) w - X (wienerUnitTime s) w) =
        gaussianReal 0 (nndist (t : ℝ) (s : ℝ)) at h
      rwa [hv] at h
    let G (w : PlanarPath) := w t - w s
    have hG : Measurable G := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
    have hComp : G ∘ T = pairToComplex ∘ Prod.map F F := by
      funext z
      simp only [G, T, combineRealWienerPaths, ContinuousMap.coe_mk, Function.comp_apply,
        pairToComplex, F, Prod.map_fst, Prod.map_snd, Complex.ofReal_sub]
      ring
    change Measure.map G (Measure.map T (P.prod P)) = gaussianIncrement v
    rw [Measure.map_map hG hT, hComp,
      ← Measure.map_map continuous_pairToComplex.measurable (hF.prodMap hF),
      ← Measure.map_prod_map P P hF hF, hLaw]
    rfl

end TwoCoordinates

/-- Canonical standard planar Brownian motion on the unit time interval. -/
noncomputable def planarWienerMeasure : Measure PlanarPath :=
  Measure.map (combineRealWienerPaths realWienerPath)
    (realGaussianProductLaw.prod realGaussianProductLaw)

theorem isPlanarWienerLaw_planarWienerMeasure : IsPlanarWienerLaw planarWienerMeasure :=
  isPlanarWienerLaw_of_continuousVersion isPreBrownianReal_realGaussianProductLaw
    measurable_realWienerPath realWienerPath_eval_ae_eq

#print axioms isPlanarWienerLaw_planarWienerMeasure

end BrownianWinding

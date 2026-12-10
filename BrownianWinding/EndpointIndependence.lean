import BrownianWinding.Paths
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import Mathlib.Tactic.Abel

namespace BrownianWinding

open ProbabilityTheory MeasureTheory Set
open scoped NNReal ENNReal ProbabilityTheory

private noncomputable def planarCoordinates : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap

private theorem gaussianIncrement_eq_map (v : ℝ≥0) :
    gaussianIncrement v = Measure.map planarCoordinates
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  unfold gaussianIncrement
  congr 1
  funext p
  exact (Complex.equivRealProdCLM_symm_apply p).symm

theorem gaussianIncrement_isGaussian (v : ℝ≥0) : IsGaussian (gaussianIncrement v) := by
  rw [gaussianIncrement_eq_map]
  infer_instance

private theorem gaussianIncrement_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {v : ℝ≥0} (hX : AEMeasurable X P)
    (hLaw : Measure.map X P = gaussianIncrement v) : HasGaussianLaw X P := by
  have := gaussianIncrement_isGaussian v
  exact (show HasLaw X (gaussianIncrement v) P from ⟨hX, hLaw⟩).hasGaussianLaw

/-- The covariance of two real linear observations of the isotropic increment. -/
theorem gaussianIncrement_covariance (v : ℝ≥0) (L M : StrongDual ℝ ℂ) :
    cov[L, M; gaussianIncrement v] = (v : ℝ) * (L 1 * M 1 + L Complex.I * M Complex.I) := by
  let γ : Measure ℝ := gaussianReal 0 v
  let Q : Measure (ℝ × ℝ) := γ.prod γ
  let x : ℝ × ℝ → ℝ := Prod.fst
  let y : ℝ × ℝ → ℝ := Prod.snd
  have hX : HasLaw x γ Q := ⟨measurable_fst.aemeasurable, by simp [x, Q, γ]⟩
  have hY : HasLaw y γ Q := ⟨measurable_snd.aemeasurable, by simp [y, Q, γ]⟩
  have hLpX : MemLp x 2 Q := hX.hasGaussianLaw.memLp_two
  have hLpY : MemLp y 2 Q := hY.hasGaussianLaw.memLp_two
  have hXX : cov[x, x; Q] = (v : ℝ) := by
    rw [covariance_self hX.aemeasurable, hX.variance_eq]
    exact variance_id_gaussianReal
  have hYY : cov[y, y; Q] = (v : ℝ) := by
    rw [covariance_self hY.aemeasurable, hY.variance_eq]
    exact variance_id_gaussianReal
  have hXY : cov[x, y; Q] = 0 := by
    have hInd : IndepFun x y Q := indepFun_prod (μ := γ) (ν := γ) measurable_id measurable_id
    exact hInd.covariance_eq_zero hLpX hLpY
  have hYX : cov[y, x; Q] = 0 := by rw [covariance_comm, hXY]
  have hsplit (A : StrongDual ℝ ℂ) : (fun p => A (planarCoordinates p)) =
      A 1 • x + A Complex.I • y := by
    funext p
    have hp : planarCoordinates p = p.1 • (1 : ℂ) + p.2 • Complex.I := by
      simp [planarCoordinates, Complex.equivRealProdCLM_symm_apply, Complex.real_smul]
    rw [hp, map_add, map_smul, map_smul]
    simp [x, y, mul_comm]
  rw [gaussianIncrement_eq_map]
  change cov[L, M; Q.map planarCoordinates] = _
  rw [covariance_map_fun L.continuous.measurable.aestronglyMeasurable
    M.continuous.measurable.aestronglyMeasurable planarCoordinates.continuous.measurable.aemeasurable]
  rw [hsplit L, hsplit M,
    covariance_add_left (hLpX.const_smul _) (hLpY.const_smul _) ((hLpX.const_smul _).add (hLpY.const_smul _)),
    covariance_add_right (hLpX.const_smul _) (hLpX.const_smul _) (hLpY.const_smul _),
    covariance_add_right (hLpY.const_smul _) (hLpX.const_smul _) (hLpY.const_smul _)]
  simp only [covariance_smul_left, covariance_smul_right, hXX, hYY, hXY, hYX, mul_zero, zero_add, add_zero]
  ring

/-- The actual one-time law, including the degenerate initial value. -/
theorem wiener_eval_law {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (t : unitInterval) :
    HasLaw (fun w : PlanarPath => w t) (gaussianIncrement (t : ℝ).toNNReal) μ := by
  refine ⟨(ContinuousMap.measurable_eval t).aemeasurable, ?_⟩
  calc
    _ = Measure.map (fun w : PlanarPath => w t - w 0) μ := by
      apply Measure.map_congr
      filter_upwards [hμ.startsAtZero] with w hw
      simp [hw]
    _ = _ := by
      have hb := hμ.gaussianIncrements (0 : unitInterval) t (by simp)
      have ht : (⟨(t : ℝ) - ((0 : unitInterval) : ℝ), by simpa using t.property.1⟩ : ℝ≥0) =
          (t : ℝ).toNNReal := by
        apply NNReal.eq
        change (t : ℝ) - ((0 : unitInterval) : ℝ) = (((t : ℝ).toNNReal) : ℝ)
        rw [Real.coe_toNNReal _ t.property.1]
        simp
      rw [ht] at hb
      exact hb

/-- The actual complex path evaluations form a Gaussian process. -/
theorem wiener_isGaussianProcess {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    IsGaussianProcess (fun t : unitInterval => fun w : PlanarPath => w t) μ := by
  have hMarginal (t : unitInterval) : HasGaussianLaw (fun w : PlanarPath => w t) μ :=
    gaussianIncrement_hasGaussianLaw (wiener_eval_law hμ t).aemeasurable
      (wiener_eval_law hμ t).map_eq
  exact HasIndepIncrements.isGaussianProcess hMarginal hμ.startsAtZero hμ.indepIncrements

/-- Cross covariance of the actual terminal value with the pinned residual, tested
against arbitrary continuous real linear forms. -/
theorem wiener_terminal_residual_covariance_zero {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (t : unitInterval) (L M : StrongDual ℝ ℂ) :
    cov[fun w : PlanarPath => L (w 1), fun w => M ((bridgePath 1 0 0 w) t); μ] = 0 := by
  have := hμ.probability
  let B (s : unitInterval) (w : PlanarPath) := w s
  let D (w : PlanarPath) := w 1 - w t
  have hW := wiener_isGaussianProcess hμ
  have hLp (s : unitInterval) (A : StrongDual ℝ ℂ) : MemLp (A ∘ B s) 2 μ :=
    ((hW.hasGaussianLaw_eval s).map A).memLp_two
  have hDMeas : Measurable D :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hDG : HasGaussianLaw D μ :=
    gaussianIncrement_hasGaussianLaw hDMeas.aemeasurable
      (hμ.gaussianIncrements t 1 t.property.2)
  have hInd : IndepFun (B t) D μ :=
    hμ.indepIncrements.indepFun_eval_sub (r := 0) t.property.1 t.property.2 hμ.startsAtZero
  have hCross : cov[L ∘ D, M ∘ B t; μ] = 0 :=
    (hInd.symm.comp L.continuous.measurable M.continuous.measurable).covariance_eq_zero
      (hDG.map L).memLp_two (hLp t M)
  have hSum : L ∘ B 1 = L ∘ B t + L ∘ D := by
    funext w
    simp only [Function.comp_apply, Pi.add_apply, D, B, map_sub]
    abel
  have hCovTerm (s : unitInterval) :
      cov[L ∘ B s, M ∘ B s; μ] = (s : ℝ) * (L 1 * M 1 + L Complex.I * M Complex.I) := by
    have hF := wiener_eval_law hμ s
    rw [← covariance_map L.continuous.measurable.aestronglyMeasurable
      M.continuous.measurable.aestronglyMeasurable hF.aemeasurable, hF.map_eq,
      gaussianIncrement_covariance, Real.coe_toNNReal _ s.property.1]
  have hres : (fun w : PlanarPath => M ((bridgePath 1 0 0 w) t)) =
      M ∘ B t - (t : ℝ) • (M ∘ B 1) := by
    funext w
    change M ((1 - (t : ℝ)) • (0 : ℂ) + (t : ℝ) • (0 : ℂ) +
      Real.sqrt 1 • (w t - (t : ℝ) • w 1)) = M (w t) - (t : ℝ) • M (w 1)
    simp only [smul_zero, zero_add, Real.sqrt_one, one_smul, map_sub, map_smul]
  rw [hres]
  change cov[L ∘ B 1, M ∘ B t - (t : ℝ) • (M ∘ B 1); μ] = 0
  rw [covariance_sub_right (hLp 1 L) (hLp t M) ((hLp 1 M).const_smul _),
    covariance_smul_right, hCovTerm 1]
  have hSumCov : cov[L ∘ B 1, M ∘ B t; μ] =
      (t : ℝ) * (L 1 * M 1 + L Complex.I * M Complex.I) := by
    rw [hSum, covariance_add_left (hLp t L) (hDG.map L).memLp_two (hLp t M),
      hCross, hCovTerm t, add_zero]
  rw [hSumCov]
  simp

/-- The actual endpoint and centered planar Brownian bridge path are independent. -/
theorem wiener_terminal_indep_pinnedResidual {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    IndepFun (fun w : PlanarPath => w 1) (bridgePath 1 0 0) μ := by
  classical
  have := hμ.probability
  let B (t : unitInterval) (w : PlanarPath) := w t
  let X (_ : Unit) (w : PlanarPath) := w 1
  let Y (t : unitInterval) (w : PlanarPath) := bridgePath 1 0 0 w t
  let E (J : Finset unitInterval) (t : unitInterval) (ht : t ∈ J) : (J → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj ⟨t, ht⟩
  have hJoint : IsGaussianProcess (Sum.elim X Y) μ := by
    apply (wiener_isGaussianProcess hμ).of_isGaussianProcess
    rintro (i | t)
    · exact ⟨{1}, E _ 1 (by simp), by simp [X, E]⟩
    · let J : Finset unitInterval := {t, 1}
      refine ⟨J, E J t (by simp [J]) - (t : ℝ) • E J 1 (by simp [J]), ?_⟩
      simp [Y, E, bridgePath]
  have hMeasX (i : Unit) : AEMeasurable (X i) μ :=
    (ContinuousMap.measurable_eval _).aemeasurable
  have hMeasY (t : unitInterval) : AEMeasurable (Y t) μ := by
    change AEMeasurable (fun w : PlanarPath => (1 - (t : ℝ)) • (0 : ℂ) +
      (t : ℝ) • (0 : ℂ) + Real.sqrt 1 • (w t - (t : ℝ) • w 1)) μ
    have ht := ContinuousMap.measurable_eval (Y := ℂ) t
    have h₁ := ContinuousMap.measurable_eval (Y := ℂ) (1 : unitInterval)
    fun_prop
  have hC (i : Unit) (t : unitInterval) (L M : StrongDual ℝ ℂ) :
      cov[L ∘ X i, M ∘ Y t; μ] = 0 :=
    wiener_terminal_residual_covariance_zero hμ t L M
  have hInd := (hJoint.indepFun_of_covariance_strongDual hMeasX hMeasY hC).comp
    (measurable_pi_apply ()) measurable_id
  let coePath (g : PlanarPath) : unitInterval → ℂ := g
  change IndepFun (fun w : PlanarPath => w 1) (coePath ∘ bridgePath 1 0 0) μ at hInd
  have hM : MeasurableSpace.comap coePath inferInstance =
      (inferInstance : MeasurableSpace PlanarPath) := by
    calc
      _ = ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℂ).comap (fun g : PlanarPath => g t) := by
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        rfl
      _ = _ := ContinuousMap.measurableSpace_eq_iSup_comap_eval.symm
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp, hM] at hInd
  exact (IndepFun_iff_Indep _ _ _).2 hInd

#print axioms gaussianIncrement_covariance
#print axioms wiener_isGaussianProcess
#print axioms wiener_terminal_residual_covariance_zero
#print axioms wiener_terminal_indep_pinnedResidual

end BrownianWinding

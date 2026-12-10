import BrownianWinding.EndpointIndependence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

noncomputable section

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

/-- Regard a continuous path as its family of point evaluations. -/
def planarEvalFamily (w : PlanarPath) : unitInterval → ℂ := w

theorem measurable_planarEvalFamily : Measurable planarEvalFamily :=
  Measurable.of_eval fun t => ContinuousMap.measurable_eval t

theorem planarEvalFamily_comap :
    (inferInstance : MeasurableSpace (unitInterval → ℂ)).comap planarEvalFamily =
      (inferInstance : MeasurableSpace PlanarPath) := by
  calc
    _ = ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℂ).comap
        (fun g : PlanarPath => g t) := by
      simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    _ = _ := ContinuousMap.measurableSpace_eq_iSup_comap_eval.symm

private noncomputable def orderedObservationTime (I : Finset unitInterval)
    (i : Fin (I.card + 1)) : unitInterval :=
  if h : i = 0 then 0 else I.orderEmbOfFin rfl (i.pred h)

@[simp] private theorem orderedObservationTime_zero (I : Finset unitInterval) :
    orderedObservationTime I 0 = 0 := rfl

private theorem orderedObservationTime_of_ne_zero (I : Finset unitInterval)
    (i : Fin (I.card + 1)) (hi : i ≠ 0) :
    orderedObservationTime I i = I.orderEmbOfFin rfl (i.pred hi) := by
  rw [orderedObservationTime, dif_neg hi]

@[simp] private theorem orderedObservationTime_succ (I : Finset unitInterval) (i : Fin I.card) :
    orderedObservationTime I i.succ = I.orderEmbOfFin rfl i := by
  rw [orderedObservationTime_of_ne_zero I i.succ (Fin.succ_ne_zero _), Fin.pred_succ]

private theorem monotone_orderedObservationTime (I : Finset unitInterval) :
    Monotone (orderedObservationTime I) := by
  intro i j hij
  obtain rfl | hi := eq_or_ne i 0
  · simp
  rw [orderedObservationTime_of_ne_zero I i hi, orderedObservationTime_of_ne_zero I j (by grind)]
  exact OrderEmbedding.monotone _ (by simpa)

/-- Finite restrictions of a genuine Wiener path have the universal finite-dimensional laws. -/
theorem wiener_map_restrict_eq {μ ν : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (hν : IsPlanarWienerLaw ν) (I : Finset unitInterval) :
    Measure.map (fun w : PlanarPath => I.restrict (planarEvalFamily w)) μ =
      Measure.map (fun w : PlanarPath => I.restrict (planarEvalFamily w)) ν := by
  let time : Fin (I.card + 1) → unitInterval := orderedObservationTime I
  let incr (i : Fin I.card) (w : PlanarPath) : ℂ :=
    w (time i.succ) - w (time i.castSucc)
  let vari (i : Fin I.card) : ℝ≥0 :=
    ⟨(time i.succ : ℝ) - (time i.castSucc : ℝ),
      sub_nonneg.mpr (monotone_orderedObservationTime I (Fin.castSucc_le_succ i))⟩
  let A (x : Fin I.card → ℂ) (i : I) : ℂ := ∑ j ≤ (I.orderIsoOfFin rfl).symm i, x j
  have hA : Measurable A := by
    apply Measurable.of_eval
    intro i
    exact Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
  have hm (i : Fin I.card) : Measurable (incr i) :=
    (ContinuousMap.measurable_eval (Y := ℂ) _).sub (ContinuousMap.measurable_eval (Y := ℂ) _)
  have hv (ρ : Measure PlanarPath) (hρ : IsPlanarWienerLaw ρ) :
      Measure.map (fun w i => incr i w) ρ = Measure.pi (fun i => gaussianIncrement (vari i)) := by
    have := hρ.probability
    have hI : iIndepFun incr ρ :=
      hρ.indepIncrements _ _ (monotone_orderedObservationTime I)
    have hLaw (i : Fin I.card) : HasLaw (incr i) (gaussianIncrement (vari i)) ρ :=
      ⟨(hm i).aemeasurable, hρ.gaussianIncrements _ _
        (monotone_orderedObservationTime I (Fin.castSucc_le_succ i))⟩
    exact (hI.hasLaw_pi hLaw).map_eq
  have hf (ρ : Measure PlanarPath) (hρ : IsPlanarWienerLaw ρ) :
      Measure.map (fun w : PlanarPath => I.restrict (planarEvalFamily w)) ρ =
        (Measure.pi (fun i => gaussianIncrement (vari i))).map A := by
    have he : (fun w : PlanarPath => I.restrict (planarEvalFamily w)) =ᵐ[ρ]
        A ∘ (fun w i => incr i w) := by
      filter_upwards [hρ.startsAtZero] with w hw
      funext i
      simp only [Finset.restrict, A, Function.comp_apply, incr, planarEvalFamily]
      rw [Fin.sum_Iic_sub _ (fun j => w (time j))]
      simp [time, hw, Finset.orderEmbOfFin]
    rw [Measure.map_congr he, ← Measure.map_map hA
      (Measurable.of_eval hm), hv ρ hρ]
  exact (hf μ hμ).trans (hf ν hν).symm

/-- The canonical characterization by independent Gaussian increments determines the
probability law on the original continuous paths. -/
theorem planarWienerLaw_unique {μ ν : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (hν : IsPlanarWienerLaw ν) : μ = ν := by
  have := hμ.probability
  have := hν.probability
  have hμ' := isProjectiveLimit_map (P := μ)
    (X := fun t : unitInterval => fun w : PlanarPath => w t) measurable_planarEvalFamily.aemeasurable
  have hν' := isProjectiveLimit_map (P := ν)
    (X := fun t : unitInterval => fun w : PlanarPath => w t) measurable_planarEvalFamily.aemeasurable
  have hEq : Measure.map planarEvalFamily μ = Measure.map planarEvalFamily ν := by
    change IsProjectiveLimit (Measure.map planarEvalFamily μ)
      (fun I => Measure.map (fun w => I.restrict (planarEvalFamily w)) μ) at hμ'
    simp_rw [wiener_map_restrict_eq hμ hν] at hμ'
    exact hμ'.unique hν'
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap planarEvalFamily inferInstance] s :=
    planarEvalFamily_comap.symm ▸ hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply measurable_planarEvalFamily ht, hEq,
    Measure.map_apply measurable_planarEvalFamily ht]

private theorem gaussianIncrement_law {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {X : Ω → ℂ} {v : ℝ≥0} (hX : AEMeasurable X ρ)
    (hLaw : Measure.map X ρ = gaussianIncrement v) : HasGaussianLaw X ρ := by
  have := gaussianIncrement_isGaussian v
  exact (show HasLaw X (gaussianIncrement v) ρ from ⟨hX, hLaw⟩).hasGaussianLaw

/-- Covariance of arbitrary real linear observations at two times of the original planar Wiener path. -/
theorem wiener_eval_covariance {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (s t : unitInterval) (L M : StrongDual ℝ ℂ) :
    cov[fun w : PlanarPath => L (w s), fun w => M (w t); μ] =
      min (s : ℝ) (t : ℝ) * (L 1 * M 1 + L Complex.I * M Complex.I) := by
  have := hμ.probability
  let B (r : unitInterval) (w : PlanarPath) := w r
  have hW := wiener_isGaussianProcess hμ
  have hLp (r : unitInterval) (A : StrongDual ℝ ℂ) : MemLp (A ∘ B r) 2 μ :=
    ((hW.hasGaussianLaw_eval r).map A).memLp_two
  have hSame (r : unitInterval) (A K : StrongDual ℝ ℂ) :
      cov[A ∘ B r, K ∘ B r; μ] =
        (r : ℝ) * (A 1 * K 1 + A Complex.I * K Complex.I) := by
    have hF := wiener_eval_law hμ r
    rw [← covariance_map A.continuous.measurable.aestronglyMeasurable
      K.continuous.measurable.aestronglyMeasurable hF.aemeasurable, hF.map_eq,
      gaussianIncrement_covariance, Real.coe_toNNReal _ r.property.1]
  have hOrder (r q : unitInterval) (hrq : r ≤ q) (A K : StrongDual ℝ ℂ) :
      cov[A ∘ B r, K ∘ B q; μ] = (r : ℝ) * (A 1 * K 1 + A Complex.I * K Complex.I) := by
    let D (w : PlanarPath) := w q - w r
    have hMeas : Measurable D :=
      (ContinuousMap.measurable_eval (Y := ℂ) _).sub (ContinuousMap.measurable_eval (Y := ℂ) _)
    have hGD : HasGaussianLaw D μ :=
      gaussianIncrement_law hMeas.aemeasurable (hμ.gaussianIncrements r q hrq)
    have hInd : IndepFun (B r) D μ :=
      hμ.indepIncrements.indepFun_eval_sub (r := 0) r.property.1 hrq hμ.startsAtZero
    have hc : cov[A ∘ B r, K ∘ D; μ] = 0 :=
      (hInd.comp A.continuous.measurable K.continuous.measurable).covariance_eq_zero
        (hLp r A) (hGD.map K).memLp_two
    have he : K ∘ B q = K ∘ B r + K ∘ D := by
      funext w
      simp only [Function.comp_apply, Pi.add_apply, D, B, map_sub]
      abel
    rw [he, covariance_add_right (hLp r A) (hLp r K) (hGD.map K).memLp_two,
      hc, add_zero, hSame]
  change cov[L ∘ B s, M ∘ B t; μ] = _
  rcases le_total s t with h | h
  · rw [hOrder s t h L M, min_eq_left (show (s : ℝ) ≤ (t : ℝ) from h)]
  · rw [covariance_comm, hOrder t s h M L, min_eq_right (show (t : ℝ) ≤ (s : ℝ) from h)]
    ring

end BrownianWinding

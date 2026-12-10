import BrownianWinding.EndpointIndependence
import BrownianWinding.FirstEntranceOccupation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic.FinCases

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-- Stop the time parameter at the specified cutoff. -/
noncomputable def clippedTime (s t : unitInterval) : unitInterval :=
  ⟨min (t : ℝ) (s : ℝ), ⟨le_min t.2.1 s.2.1, (min_le_left _ _).trans t.2.2⟩⟩

theorem continuous_clippedTime (s : unitInterval) : Continuous (clippedTime s) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.min continuous_const

theorem clippedTime_le (s t : unitInterval) : clippedTime s t ≤ s := min_le_right _ _

theorem clippedTime_eq_of_le {s t : unitInterval} (ht : t ≤ s) : clippedTime s t = t :=
  Subtype.ext (min_eq_left ht)

/-- View a path's prefix as a full path that is constant after its cutoff. -/
noncomputable def clippedPrefix (s : unitInterval) (w : PlanarPath) : PlanarPath :=
  ⟨fun t => w (clippedTime s t), w.continuous.comp (continuous_clippedTime s)⟩

theorem measurable_clippedPrefix (s : unitInterval) : Measurable (clippedPrefix s) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact ContinuousMap.measurable_eval (clippedTime s t)

/-- A first-entrance event through a deterministic cutoff depends only on the prefix. -/
theorem clippedPrefix_preimage_firstEntranceOn (I : Finset unitInterval) (S : Set ℂ)
    (s : unitInterval) :
    (clippedPrefix s) ⁻¹' firstEntranceOn I (fun t => {w : PlanarPath | w t ∈ S}) s =
      firstEntranceOn I (fun t => {w : PlanarPath | w t ∈ S}) s := by
  ext w
  change ((clippedPrefix s w) s ∈ S ∧
      (clippedPrefix s w) ∉ ⋃ j ∈ I.filter (fun j => j < s), {p : PlanarPath | p j ∈ S}) ↔
    w s ∈ S ∧ w ∉ ⋃ j ∈ I.filter (fun j => j < s), {p : PlanarPath | p j ∈ S}
  have hEval (t : unitInterval) (ht : t ≤ s) : clippedPrefix s w t = w t := by
    change w (clippedTime s t) = w t
    rw [clippedTime_eq_of_le ht]
  have hUnion : ((clippedPrefix s w) ∈ ⋃ j ∈ I.filter (fun j => j < s),
      {p : PlanarPath | p j ∈ S}) ↔
        w ∈ ⋃ j ∈ I.filter (fun j => j < s), {p : PlanarPath | p j ∈ S} := by
    simp only [Set.mem_iUnion, exists_prop, Set.mem_setOf_eq]
    constructor
    · rintro ⟨j, hj, hw⟩
      exact ⟨j, hj, hEval j (Finset.mem_filter.1 hj).2.le ▸ hw⟩
    · rintro ⟨j, hj, hw⟩
      exact ⟨j, hj, (hEval j (Finset.mem_filter.1 hj).2.le).symm ▸ hw⟩
  rw [hEval s le_rfl, hUnion]

/-- The last increment is independent of each evaluation up to its starting time. -/
private theorem wiener_eval_indep_increment {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {a s b : unitInterval} (has : a ≤ s) (hsb : s ≤ b) :
    IndepFun (fun w : PlanarPath => w a) (fun w => w b - w s) μ := by
  let τ : Fin 4 → unitInterval := ![0, a, s, b]
  have hτ : Monotone τ := Fin.monotone_iff_le_succ.2 (by
    intro i
    fin_cases i
    · simp [τ]
    · exact has
    · exact hsb)
  have h := (hμ.indepIncrements 3 τ hτ).indepFun (show (0 : Fin 3) ≠ 2 by decide)
  change IndepFun (fun w : PlanarPath => w a - w 0) (fun w => w b - w s) μ at h
  refine h.congr ?_ .rfl
  filter_upwards [hμ.startsAtZero] with w hw
  simp [hw]

/-- A deterministic-time increment is independent of the continuous prefix
ending at the start of that increment. -/
theorem wiener_clippedPrefix_indep_increment {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {s b : unitInterval} (hsb : s ≤ b) :
    IndepFun (clippedPrefix s) (fun w : PlanarPath => w b - w s) μ := by
  classical
  letI := hμ.probability
  let D (w : PlanarPath) := w b - w s
  let X (_ : Unit) := D
  let Y (t : unitInterval) (w : PlanarPath) := w (clippedTime s t)
  let E (J : Finset unitInterval) (t : unitInterval) (ht : t ∈ J) : (J → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj ⟨t, ht⟩
  have hW := wiener_isGaussianProcess hμ
  have hJoint : IsGaussianProcess (Sum.elim X Y) μ := by
    apply hW.of_isGaussianProcess
    rintro (i | t)
    · let J : Finset unitInterval := {b, s}
      refine ⟨J, E J b (by simp [J]) - E J s (by simp [J]), ?_⟩
      simp [X, D, E]
    · exact ⟨{clippedTime s t}, E _ (clippedTime s t) (by simp), by simp [Y, E]⟩
  have hDMeas : Measurable D := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hDLaw : HasLaw D (gaussianIncrement ⟨(b : ℝ) - (s : ℝ), sub_nonneg.mpr hsb⟩) μ :=
    ⟨hDMeas.aemeasurable, hμ.gaussianIncrements s b hsb⟩
  haveI := gaussianIncrement_isGaussian ⟨(b : ℝ) - (s : ℝ), sub_nonneg.mpr hsb⟩
  have hMeasX (i : Unit) : AEMeasurable (X i) μ := hDMeas.aemeasurable
  have hMeasY (t : unitInterval) : AEMeasurable (Y t) μ := (ContinuousMap.measurable_eval _).aemeasurable
  have hC (i : Unit) (t : unitInterval) (L M : StrongDual ℝ ℂ) :
      cov[L ∘ X i, M ∘ Y t; μ] = 0 := by
    have hInd := wiener_eval_indep_increment hμ (clippedTime_le s t) hsb
    exact (hInd.symm.comp L.continuous.measurable M.continuous.measurable).covariance_eq_zero
      (hDLaw.hasGaussianLaw.map L).memLp_two
      ((hW.hasGaussianLaw_eval (clippedTime s t)).map M).memLp_two
  have hInd := (hJoint.indepFun_of_covariance_strongDual hMeasX hMeasY hC).comp
    (measurable_pi_apply ()) measurable_id
  let coePath (g : PlanarPath) : unitInterval → ℂ := g
  change IndepFun D (coePath ∘ clippedPrefix s) μ at hInd
  have hM : MeasurableSpace.comap coePath inferInstance =
      (inferInstance : MeasurableSpace PlanarPath) := by
    calc
      _ = ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℂ).comap (fun g : PlanarPath => g t) := by
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp] <;> rfl
      _ = _ := ContinuousMap.measurableSpace_eq_iSup_comap_eval.symm
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp, hM] at hInd
  exact ((IndepFun_iff_Indep D (clippedPrefix s) μ).2 hInd).symm

#print axioms wiener_clippedPrefix_indep_increment

theorem wiener_clippedPrefix_indep_lastIncrement {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (s : unitInterval) :
    IndepFun (clippedPrefix s) (fun w : PlanarPath => w 1 - w s) μ :=
  wiener_clippedPrefix_indep_increment hμ s.2.2

#print axioms wiener_clippedPrefix_indep_lastIncrement

end BrownianWinding

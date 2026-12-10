import BrownianWinding.RadialLaplaceUniqueness
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Prod

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

abbrev PositiveLiftedEndpoint := PositiveRadius × ℝ

noncomputable def radialTiltMeasure (μ : Measure PositiveLiftedEndpoint) (w : PositiveRadius → ℝ≥0) : Measure PositiveLiftedEndpoint :=
  μ.withDensity (fun z => (w z.1 : ℝ≥0∞))

private theorem map_withDensity_by_composition {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {T : X → Y} (hT : Measurable T) {w : Y → ℝ≥0∞} (hw : Measurable w) :
    Measure.map T (μ.withDensity (w ∘ T)) = (Measure.map T μ).withDensity w := by
  ext A hA
  rw [Measure.map_apply hT hA, withDensity_apply _ (hA.preimage hT), withDensity_apply _ hA,
    ← lintegral_indicator (hA.preimage hT), ← lintegral_indicator hA,
    lintegral_map (hw.indicator hA) hT]
  apply lintegral_congr
  intro z
  by_cases hz : T z ∈ A <;> simp [hz]

private noncomputable def positiveAngularProjection (μ : Measure PositiveLiftedEndpoint) (p : ℝ → ℝ) :
    Measure PositiveRadius :=
  Measure.map Prod.fst (μ.withDensity (fun z => ((p z.2).toNNReal : ℝ≥0∞)))

private theorem integral_positiveAngularProjection (μ : Measure PositiveLiftedEndpoint) {p : ℝ → ℝ}
    (hp : Measurable p) {g : PositiveRadius → ℝ} (hg : Measurable g) :
    (∫ r, g r ∂positiveAngularProjection μ p) =
      ∫ z : PositiveLiftedEndpoint, ((p z.2).toNNReal : ℝ) * g z.1 ∂μ := by
  unfold positiveAngularProjection
  rw [integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  let weight (z : PositiveLiftedEndpoint) : ℝ≥0 := (p z.2).toNNReal
  have hWeight : Measurable weight := (hp.comp measurable_snd).real_toNNReal
  have h := integral_withDensity_eq_integral_smul (μ := μ) hWeight
    (fun z : PositiveLiftedEndpoint => g z.1)
  simpa only [weight, NNReal.smul_def, smul_eq_mul] using h

private theorem finite_positiveAngularProjection (μ : Measure PositiveLiftedEndpoint) [IsFiniteMeasure μ]
    {p : ℝ → ℝ} (hp : ∀ θ, |p θ| ≤ 1) : IsFiniteMeasure (positiveAngularProjection μ p) := by
  have hBound : μ.withDensity (fun z : PositiveLiftedEndpoint => ((p z.2).toNNReal : ℝ≥0∞)) ≤ μ := by
    calc
      _ ≤ μ.withDensity 1 := withDensity_mono (ae_of_all _ fun z => by
        have hNN : (p z.2).toNNReal ≤ 1 := by
          have hReal : ((p z.2).toNNReal : ℝ) ≤ 1 := by
            rw [Real.coe_toNNReal']
            exact max_le (le_trans (le_abs_self _) (hp z.2)) zero_le_one
          exact_mod_cast hReal
        change ((p z.2).toNNReal : ℝ≥0∞) ≤ (1 : ℝ≥0∞)
        exact_mod_cast hNN)
      _ = _ := withDensity_one
  letI := isFiniteMeasure_of_le μ hBound
  unfold positiveAngularProjection
  infer_instance

private theorem positiveAngularProjection_tilt (μ : Measure PositiveLiftedEndpoint) {w : PositiveRadius → ℝ≥0}
    (hw : Measurable w) {p : ℝ → ℝ} (hp : Measurable p) :
    positiveAngularProjection (radialTiltMeasure μ w) p =
      (positiveAngularProjection μ p).withDensity (fun r => (w r : ℝ≥0∞)) := by
  let U (z : PositiveLiftedEndpoint) : ℝ≥0∞ := (w z.1 : ℝ≥0∞)
  let V (z : PositiveLiftedEndpoint) : ℝ≥0∞ := ((p z.2).toNNReal : ℝ≥0∞)
  have hU : Measurable U := hw.coe_nnreal_ennreal.comp measurable_fst
  have hV : Measurable V := hp.real_toNNReal.coe_nnreal_ennreal.comp measurable_snd
  change Measure.map Prod.fst ((μ.withDensity U).withDensity V) = _
  rw [← withDensity_mul μ hU hV, mul_comm U V, withDensity_mul μ hV hU]
  exact map_withDensity_by_composition (μ.withDensity V) measurable_fst hw.coe_nnreal_ennreal

private theorem integrable_real_test {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hBound : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hBound x)⟩

private theorem real_positivePart_sub_negativePart (x : ℝ) :
    (x.toNNReal : ℝ) - ((-x).toNNReal : ℝ) = x := by
  simp only [Real.coe_toNNReal']
  by_cases h : 0 ≤ x
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]

private theorem integral_signed_projection (μ : Measure PositiveLiftedEndpoint) [IsFiniteMeasure μ]
    {p : ℝ → ℝ} (hp : Measurable p) (hb : ∀ θ, |p θ| ≤ 1)
    {g : PositiveRadius → ℝ} (hg : Measurable g) (hgb : ∀ r, |g r| ≤ 1) :
    (∫ z : PositiveLiftedEndpoint, p z.2 * g z.1 ∂μ) =
      (∫ r, g r ∂positiveAngularProjection μ p) - ∫ r, g r ∂positiveAngularProjection μ (fun θ => -p θ) := by
  rw [integral_positiveAngularProjection μ hp hg,
    integral_positiveAngularProjection μ (p := fun θ : ℝ => -p θ) hp.neg hg]
  have hPart (f : ℝ → ℝ) (hF : Measurable f) (hf : ∀ θ, |f θ| ≤ 1) :
      Integrable (fun z : PositiveLiftedEndpoint => ((f z.2).toNNReal : ℝ) * g z.1) μ := by
    apply integrable_real_test ((hF.real_toNNReal.coe_nnreal_real.comp measurable_snd).mul (hg.comp measurable_fst))
    intro z
    change |((f z.2).toNNReal : ℝ) * g z.1| ≤ 1
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg ((f z.2).toNNReal))]
    have hPlus : ((f z.2).toNNReal : ℝ) ≤ 1 := by
      rw [Real.coe_toNNReal']
      exact max_le ((le_abs_self _).trans (hf z.2)) zero_le_one
    exact (mul_le_mul hPlus (hgb z.1) (abs_nonneg _) zero_le_one).trans_eq (by simp)
  rw [← integral_sub (hPart p hp hb) (hPart (fun θ => -p θ) hp.neg (fun θ => by simpa using hb θ))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change p z.2 * g z.1 = ((p z.2).toNNReal : ℝ) * g z.1 - ((-p z.2).toNNReal : ℝ) * g z.1
  rw [← sub_mul, real_positivePart_sub_negativePart]

private noncomputable def mixedProjection (μ ν : Measure PositiveLiftedEndpoint) (p : ℝ → ℝ) : Measure PositiveRadius :=
  positiveAngularProjection μ p + positiveAngularProjection ν (fun θ => -p θ)

private theorem finite_mixedProjection (μ ν : Measure PositiveLiftedEndpoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : ℝ → ℝ} (hp : ∀ θ, |p θ| ≤ 1) : IsFiniteMeasure (mixedProjection μ ν p) := by
  letI := finite_positiveAngularProjection μ hp
  letI := finite_positiveAngularProjection ν (p := fun θ => -p θ) (fun θ => by simpa using hp θ)
  unfold mixedProjection
  infer_instance

private theorem integral_mixedProjection (μ ν : Measure PositiveLiftedEndpoint) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : ℝ → ℝ} (hp : ∀ θ, |p θ| ≤ 1) {g : PositiveRadius → ℝ}
    (hg : Measurable g) (hb : ∀ r, |g r| ≤ 1) :
    (∫ r, g r ∂mixedProjection μ ν p) =
      (∫ r, g r ∂positiveAngularProjection μ p) + ∫ r, g r ∂positiveAngularProjection ν (fun θ => -p θ) := by
  letI := finite_positiveAngularProjection μ hp
  letI := finite_positiveAngularProjection ν (p := fun θ => -p θ) (fun θ => by simpa using hp θ)
  exact integral_add_measure (integrable_real_test hg hb) (integrable_real_test hg hb)

noncomputable def integerRadialLaplaceTest (n : ℕ) (r : PositiveRadius) : ℝ :=
  Real.exp (-(n : ℝ) * (r : ℝ) ^ 2)

private theorem measurable_radialTest (n : ℕ) : Measurable (integerRadialLaplaceTest n) := by
  unfold integerRadialLaplaceTest
  fun_prop

private theorem abs_radialTest_le_one (n : ℕ) (r : PositiveRadius) : |integerRadialLaplaceTest n r| ≤ 1 := by
  rw [integerRadialLaplaceTest, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _)

/-- Weighted integer Laplace tests determine every bounded radial test of the
unweighted angular signed integral. The positive and negative parts are
handled as ordinary finite measures. -/
theorem integral_radial_mul_angle_eq_of_weightedIntegerLaplace {μ ν : Measure PositiveLiftedEndpoint}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {w : PositiveRadius → ℝ≥0} (hw : Measurable w)
    (hwPos : ∀ r, w r ≠ 0) [IsFiniteMeasure (radialTiltMeasure μ w)] [IsFiniteMeasure (radialTiltMeasure ν w)]
    {p : ℝ → ℝ} (hp : Measurable p) (hpb : ∀ θ, |p θ| ≤ 1)
    (h : ∀ n : ℕ, (∫ z : PositiveLiftedEndpoint, p z.2 * integerRadialLaplaceTest n z.1 ∂radialTiltMeasure μ w) =
      ∫ z : PositiveLiftedEndpoint, p z.2 * integerRadialLaplaceTest n z.1 ∂radialTiltMeasure ν w)
    {g : PositiveRadius → ℝ} (hg : Measurable g) (hgb : ∀ r, |g r| ≤ 1) :
    (∫ z : PositiveLiftedEndpoint, p z.2 * g z.1 ∂μ) = ∫ z : PositiveLiftedEndpoint, p z.2 * g z.1 ∂ν := by
  letI := finite_mixedProjection (radialTiltMeasure μ w) (radialTiltMeasure ν w) hpb
  letI := finite_mixedProjection (radialTiltMeasure ν w) (radialTiltMeasure μ w) hpb
  have hTilt : mixedProjection (radialTiltMeasure μ w) (radialTiltMeasure ν w) p = mixedProjection (radialTiltMeasure ν w) (radialTiltMeasure μ w) p := by
    apply positiveRadiusMeasure_eq_of_integerLaplace
    intro n
    change (∫ r, integerRadialLaplaceTest n r ∂mixedProjection (radialTiltMeasure μ w) (radialTiltMeasure ν w) p) =
      ∫ r, integerRadialLaplaceTest n r ∂mixedProjection (radialTiltMeasure ν w) (radialTiltMeasure μ w) p
    rw [integral_mixedProjection _ _ hpb (measurable_radialTest n) (abs_radialTest_le_one n),
      integral_mixedProjection _ _ hpb (measurable_radialTest n) (abs_radialTest_le_one n)]
    have hμ := integral_signed_projection (radialTiltMeasure μ w) hp hpb (measurable_radialTest n) (abs_radialTest_le_one n)
    have hν := integral_signed_projection (radialTiltMeasure ν w) hp hpb (measurable_radialTest n) (abs_radialTest_le_one n)
    linarith only [h n, hμ, hν]
  have hWeight (ρ σ : Measure PositiveLiftedEndpoint) : mixedProjection (radialTiltMeasure ρ w) (radialTiltMeasure σ w) p =
      (mixedProjection ρ σ p).withDensity (fun r => (w r : ℝ≥0∞)) := by
    unfold mixedProjection
    rw [positiveAngularProjection_tilt ρ hw hp,
      positiveAngularProjection_tilt σ hw (p := fun θ : ℝ => -p θ) hp.neg,
      withDensity_add_measure]
  rw [hWeight μ ν, hWeight ν μ] at hTilt
  have hPos (r : PositiveRadius) : (w r : ℝ≥0∞) ≠ 0 ∧ (w r : ℝ≥0∞) ≠ ∞ :=
    ⟨by exact_mod_cast hwPos r, ENNReal.coe_ne_top⟩
  have hMix : mixedProjection μ ν p = mixedProjection ν μ p :=
    measure_eq_of_finitePositiveWeight hw.coe_nnreal_ennreal (ae_of_all _ hPos) (ae_of_all _ hPos) hTilt
  have hi := congrArg (fun m : Measure PositiveRadius => ∫ r, g r ∂m) hMix
  rw [integral_mixedProjection μ ν hpb hg hgb, integral_mixedProjection ν μ hpb hg hgb] at hi
  linarith only [hi, integral_signed_projection μ hp hpb hg hgb, integral_signed_projection ν hp hpb hg hgb]

private noncomputable def angleFourierTest (ξ : ℝ) (q : PositiveRadius → ℝ) (z : PositiveLiftedEndpoint) : ℂ :=
  (q z.1 : ℂ) * Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I)

private theorem integrable_angleFourierTest {μ : Measure PositiveLiftedEndpoint} [IsFiniteMeasure μ]
    (ξ : ℝ) {q : PositiveRadius → ℝ} (hq : Measurable q) (hb : ∀ r, |q r| ≤ 1) :
    Integrable (angleFourierTest ξ q) μ := by
  have hPhase : Measurable (fun z : PositiveLiftedEndpoint =>
      Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have hQ : Measurable (fun z : PositiveLiftedEndpoint => (q z.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hq.comp measurable_fst)
  refine ⟨(hQ.mul hPhase).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun z => ?_)⟩
  change ‖(q z.1 : ℂ) * Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I)‖ ≤ 1
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hb z.1

private theorem re_integral_angleFourierTest {μ : Measure PositiveLiftedEndpoint} [IsFiniteMeasure μ]
    (ξ : ℝ) {q : PositiveRadius → ℝ} (hq : Measurable q) (hb : ∀ r, |q r| ≤ 1) :
    (∫ z, angleFourierTest ξ q z ∂μ).re = ∫ z : PositiveLiftedEndpoint, Real.cos (ξ * z.2) * q z.1 ∂μ := by
  change Complex.reCLM (∫ z, angleFourierTest ξ q z ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (integrable_angleFourierTest ξ hq hb)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change ((q z.1 : ℂ) * Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, mul_comm (q z.1) (Real.cos (ξ * z.2))]

private theorem im_integral_angleFourierTest {μ : Measure PositiveLiftedEndpoint} [IsFiniteMeasure μ]
    (ξ : ℝ) {q : PositiveRadius → ℝ} (hq : Measurable q) (hb : ∀ r, |q r| ≤ 1) :
    (∫ z, angleFourierTest ξ q z ∂μ).im = ∫ z : PositiveLiftedEndpoint, Real.sin (ξ * z.2) * q z.1 ∂μ := by
  change Complex.imCLM (∫ z, angleFourierTest ξ q z ∂μ) = _
  rw [← Complex.imCLM.integral_comp_comm (integrable_angleFourierTest ξ hq hb)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change ((q z.1 : ℂ) * Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I)).im = _
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im, mul_comm (q z.1) (Real.sin (ξ * z.2))]

private theorem charFun_radialRestriction (μ : Measure PositiveLiftedEndpoint) {S : Set PositiveRadius}
    (hS : MeasurableSet S) (ξ : ℝ) :
    charFun (Measure.map Prod.snd (μ.restrict (Prod.fst ⁻¹' S))) ξ =
        ∫ z, angleFourierTest ξ (S.indicator (fun _ => 1)) z ∂μ := by
  classical
  have hPhase : Measurable (fun θ : ℝ => Complex.exp ((ξ : ℂ) * (θ : ℂ) * Complex.I)) := by fun_prop
  rw [charFun_apply_real]
  rw [integral_map measurable_snd.aemeasurable hPhase.aestronglyMeasurable]
  rw [← integral_indicator (hS.preimage measurable_fst)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (Prod.fst ⁻¹' S).indicator
    (fun z : PositiveLiftedEndpoint => Complex.exp ((ξ : ℂ) * (z.2 : ℂ) * Complex.I)) z =
      angleFourierTest ξ (S.indicator (fun _ => 1)) z
  by_cases hz : z.1 ∈ S <;> simp [angleFourierTest, hz, Complex.ofReal_mul]

private theorem finite_of_zeroFrequency {μ ν : Measure PositiveLiftedEndpoint} [IsFiniteMeasure μ]
    {w : PositiveRadius → ℝ≥0} (hw : Measurable w) (hwPos : ∀ r, w r ≠ 0)
    [IsFiniteMeasure (radialTiltMeasure μ w)] [IsFiniteMeasure (radialTiltMeasure ν w)]
    (h : ∀ n, (∫ z, angleFourierTest 0 (integerRadialLaplaceTest n) z ∂radialTiltMeasure μ w) =
      ∫ z, angleFourierTest 0 (integerRadialLaplaceTest n) z ∂radialTiltMeasure ν w) : IsFiniteMeasure ν := by
  have hTilt : Measure.map Prod.fst (radialTiltMeasure μ w) = Measure.map Prod.fst (radialTiltMeasure ν w) := by
    apply positiveRadiusMeasure_eq_of_integerLaplace
    intro n
    change (∫ r, integerRadialLaplaceTest n r ∂Measure.map Prod.fst (radialTiltMeasure μ w)) =
      ∫ r, integerRadialLaplaceTest n r ∂Measure.map Prod.fst (radialTiltMeasure ν w)
    rw [integral_map measurable_fst.aemeasurable (measurable_radialTest n).aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable (measurable_radialTest n).aestronglyMeasurable]
    have heq := congrArg Complex.re (h n)
    rw [re_integral_angleFourierTest 0 (measurable_radialTest n) (abs_radialTest_le_one n),
      re_integral_angleFourierTest 0 (measurable_radialTest n) (abs_radialTest_le_one n)] at heq
    simpa [integerRadialLaplaceTest] using heq
  have hMap (ρ : Measure PositiveLiftedEndpoint) :
      Measure.map Prod.fst (radialTiltMeasure ρ w) =
        (Measure.map Prod.fst ρ).withDensity (fun r => (w r : ℝ≥0∞)) := by
    have hDensity :
        ((fun r : PositiveRadius => (w r : ℝ≥0∞)) ∘ (Prod.fst : PositiveLiftedEndpoint → PositiveRadius)) =
          fun z : PositiveLiftedEndpoint => (w z.1 : ℝ≥0∞) := by
      funext z
      rfl
    have h := map_withDensity_by_composition ρ (T := Prod.fst) measurable_fst
      (w := fun r : PositiveRadius => (w r : ℝ≥0∞)) hw.coe_nnreal_ennreal
    rw [hDensity] at h
    exact h
  rw [hMap μ, hMap ν] at hTilt
  have hPos (r : PositiveRadius) : (w r : ℝ≥0∞) ≠ 0 ∧ (w r : ℝ≥0∞) ≠ ∞ :=
    ⟨by exact_mod_cast hwPos r, ENNReal.coe_ne_top⟩
  have hProj : Measure.map Prod.fst μ = Measure.map Prod.fst ν :=
    measure_eq_of_finitePositiveWeight hw.coe_nnreal_ennreal (ae_of_all _ hPos) (ae_of_all _ hPos) hTilt
  have hMass : μ univ = ν univ := by
    have heq := congrArg (fun m : Measure PositiveRadius => m univ) hProj
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] using heq
  exact ⟨hMass ▸ measure_lt_top μ univ⟩

/-- Weighted radial Laplace and angular Fourier tests determine a finite joint
law on positive radii and real lifted angles. The positive radial weight may
vary with the angular Fourier frequency. -/
theorem jointMeasure_eq_of_weightedIntegerLaplaceFourier {μ ν : Measure PositiveLiftedEndpoint}
    [IsFiniteMeasure μ]
    (w : ℝ → PositiveRadius → ℝ≥0) (hw : ∀ ξ, Measurable (w ξ)) (hwPos : ∀ ξ r, w ξ r ≠ 0)
    (hμ : ∀ ξ, IsFiniteMeasure (radialTiltMeasure μ (w ξ)))
    (hν : ∀ ξ, IsFiniteMeasure (radialTiltMeasure ν (w ξ)))
    (h : ∀ (ξ : ℝ) (n : ℕ),
      (∫ z : PositiveLiftedEndpoint, (integerRadialLaplaceTest n z.1 : ℂ) *
        Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I) ∂radialTiltMeasure μ (w ξ)) =
      ∫ z : PositiveLiftedEndpoint, (integerRadialLaplaceTest n z.1 : ℂ) *
        Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I) ∂radialTiltMeasure ν (w ξ)) :
    μ = ν := by
  classical
  letI : IsFiniteMeasure (radialTiltMeasure μ (w 0)) := hμ 0
  letI : IsFiniteMeasure (radialTiltMeasure ν (w 0)) := hν 0
  letI : IsFiniteMeasure ν := finite_of_zeroFrequency (hw 0) (hwPos 0) (h 0)
  apply Measure.ext_prod
  intro S A hS hA
  let m := Measure.map Prod.snd (μ.restrict (Prod.fst ⁻¹' S))
  let v := Measure.map Prod.snd (ν.restrict (Prod.fst ⁻¹' S))
  letI : IsFiniteMeasure m := by dsimp [m]; infer_instance
  letI : IsFiniteMeasure v := by dsimp [v]; infer_instance
  have hSlice : m = v := by
    apply Measure.ext_of_charFun
    funext ξ
    letI := hμ ξ
    letI := hν ξ
    let g : PositiveRadius → ℝ := S.indicator (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator hS
    have hgb (r) : |g r| ≤ 1 := by by_cases hr : r ∈ S <;> simp [g, hr]
    change charFun (Measure.map Prod.snd (μ.restrict (Prod.fst ⁻¹' S))) ξ =
      charFun (Measure.map Prod.snd (ν.restrict (Prod.fst ⁻¹' S))) ξ
    rw [charFun_radialRestriction μ hS, charFun_radialRestriction ν hS]
    apply Complex.ext
    · rw [re_integral_angleFourierTest ξ hg hgb, re_integral_angleFourierTest ξ hg hgb]
      apply integral_radial_mul_angle_eq_of_weightedIntegerLaplace (hw ξ) (hwPos ξ)
        (by fun_prop : Measurable (fun θ => Real.cos (ξ * θ))) (fun θ => Real.abs_cos_le_one _) ?_ hg hgb
      intro n
      have heq := congrArg Complex.re (h ξ n)
      exact (re_integral_angleFourierTest ξ (measurable_radialTest n) (abs_radialTest_le_one n)).symm.trans
        (heq.trans (re_integral_angleFourierTest ξ (measurable_radialTest n) (abs_radialTest_le_one n)))
    · rw [im_integral_angleFourierTest ξ hg hgb, im_integral_angleFourierTest ξ hg hgb]
      apply integral_radial_mul_angle_eq_of_weightedIntegerLaplace (hw ξ) (hwPos ξ)
        (by fun_prop : Measurable (fun θ => Real.sin (ξ * θ))) (fun θ => Real.abs_sin_le_one _) ?_ hg hgb
      intro n
      have heq := congrArg Complex.im (h ξ n)
      exact (im_integral_angleFourierTest ξ (measurable_radialTest n) (abs_radialTest_le_one n)).symm.trans
        (heq.trans (im_integral_angleFourierTest ξ (measurable_radialTest n) (abs_radialTest_le_one n)))
  have hMass (ρ : Measure PositiveLiftedEndpoint) :
      (Measure.map Prod.snd (ρ.restrict (Prod.fst ⁻¹' S))) A = ρ (S ×ˢ A) := by
    rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (hA.preimage measurable_snd)]
    congr 1
    ext z
    simp [and_comm]
  have hM := congrArg (fun m : Measure ℝ => m A) hSlice
  change (Measure.map Prod.snd (μ.restrict (Prod.fst ⁻¹' S))) A =
    (Measure.map Prod.snd (ν.restrict (Prod.fst ⁻¹' S))) A at hM
  simpa only [hMass] using hM


/-- On a fixed frequency, the integer radial tests identify the angular
weighted integral with integration against a real positive radial measure. -/
theorem integral_fixedFrequency_eq_radial_of_integerLaplace
    {μ : Measure PositiveLiftedEndpoint} [IsFiniteMeasure μ]
    {κ : Measure PositiveRadius} [IsFiniteMeasure κ] (ξ : ℝ)
    (h : ∀ j : ℕ,
      (∫ z : PositiveLiftedEndpoint, (integerRadialLaplaceTest j z.1 : ℂ) *
        Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I) ∂μ) =
        ((∫ r, integerRadialLaplaceTest j r ∂κ : ℝ) : ℂ))
    {g : PositiveRadius → ℝ} (hg : Measurable g) (hb : ∀ r, |g r| ≤ 1) :
    (∫ z : PositiveLiftedEndpoint, (g z.1 : ℂ) *
      Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I) ∂μ) = ((∫ r, g r ∂κ : ℝ) : ℂ) := by
  let J (r : PositiveRadius) : PositiveLiftedEndpoint := (r, 0)
  let ν := Measure.map J κ
  have hJ : Measurable J := measurable_id.prodMk measurable_const
  letI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hMap (p : ℝ → ℝ) (hp : Measurable p) (f : PositiveRadius → ℝ) (hf : Measurable f) :
      (∫ z : PositiveLiftedEndpoint, p z.2 * f z.1 ∂ν) = ∫ r, p 0 * f r ∂κ := by
    have hm := (hp.comp measurable_snd).mul (hf.comp measurable_fst)
    exact integral_map hJ.aemeasurable hm.aestronglyMeasurable
  have hone (ρ : Measure PositiveLiftedEndpoint) : radialTiltMeasure ρ (fun _ => 1) = ρ := by
    simp [radialTiltMeasure, withDensity_one]
  letI : IsFiniteMeasure (radialTiltMeasure μ fun _ => 1) := by rw [hone]; infer_instance
  letI : IsFiniteMeasure (radialTiltMeasure ν fun _ => 1) := by rw [hone]; infer_instance
  have hAux (p : ℝ → ℝ) (hp : Measurable p) (hpb : ∀ a, |p a| ≤ 1)
      (hLap : ∀ j, (∫ z : PositiveLiftedEndpoint, p z.2 * integerRadialLaplaceTest j z.1 ∂μ) =
        ∫ r, p 0 * integerRadialLaplaceTest j r ∂κ) :
      (∫ z : PositiveLiftedEndpoint, p z.2 * g z.1 ∂μ) = ∫ r, p 0 * g r ∂κ := by
    apply (integral_radial_mul_angle_eq_of_weightedIntegerLaplace (μ := μ) (ν := ν)
      (w := fun _ => 1) measurable_const (fun _ => one_ne_zero) hp hpb ?_ hg hb).trans
      (hMap p hp g hg)
    intro j
    simpa only [hone, hMap p hp _ (measurable_radialTest j)] using hLap j
  have hCos : Measurable (fun θ : ℝ => Real.cos (ξ * θ)) := by fun_prop
  have hSin : Measurable (fun θ : ℝ => Real.sin (ξ * θ)) := by fun_prop
  change (∫ z, angleFourierTest ξ g z ∂μ) = _
  apply Complex.ext
  · rw [re_integral_angleFourierTest ξ hg hb, Complex.ofReal_re]
    apply (hAux _ hCos (fun θ => Real.abs_cos_le_one (ξ * θ)) ?_).trans
    · simp
    · intro j
      have hj := congrArg Complex.re (h j)
      change (∫ z, angleFourierTest ξ (integerRadialLaplaceTest j) z ∂μ).re = _ at hj
      rw [re_integral_angleFourierTest ξ (measurable_radialTest j) (abs_radialTest_le_one j),
        Complex.ofReal_re] at hj
      simpa using hj
  · rw [im_integral_angleFourierTest ξ hg hb, Complex.ofReal_im]
    apply (hAux _ hSin (fun θ => Real.abs_sin_le_one (ξ * θ)) ?_).trans
    · simp
    · intro j
      have hj := congrArg Complex.im (h j)
      change (∫ z, angleFourierTest ξ (integerRadialLaplaceTest j) z ∂μ).im = _ at hj
      rw [im_integral_angleFourierTest ξ (measurable_radialTest j) (abs_radialTest_le_one j),
        Complex.ofReal_im] at hj
      simpa using hj

end BrownianWinding

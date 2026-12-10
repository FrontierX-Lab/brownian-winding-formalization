import BrownianWinding.LiftedBackwardGridLimit
import BrownianWinding.LiftedEndpointGlue
import BrownianWinding.LiftedRadialCandidate

namespace BrownianWinding

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The actual joint endpoint observable in the positive-radius coordinates. -/
noncomputable def positiveLiftedWienerEndpoint (μ : Measure PlanarPath) (h : ℝ) (x y : ℂ) :
    Measure PositiveLiftedEndpoint :=
  (μ.map (liftedMotionEndpoint h x y)).map codePositiveLiftedEndpoint

private theorem ae_positive_radius_liftedMotionEndpoint {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h : ℝ} (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y) :
    ∀ᵐ w ∂μ, 0 < (liftedMotionEndpoint h x y w).1 := by
  filter_upwards [translatedMotion_ae_avoids_point hμ hh hxy] with w hw
  change 0 < ‖translatedMotion h x w 1 - y‖
  exact norm_pos_iff.2 (sub_ne_zero.2 (fun h => hw ⟨1, h⟩))

private theorem positiveLiftedWienerEndpoint_push_back {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y) :
    (positiveLiftedWienerEndpoint μ h x y).map
      (fun z : PositiveLiftedEndpoint => ((z.1 : ℝ), z.2)) = μ.map (liftedMotionEndpoint h x y) := by
  let L := liftedMotionEndpoint h x y
  let D (z : PositiveLiftedEndpoint) := ((z.1 : ℝ), z.2)
  have hD : Measurable D := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hP : MeasurableSet {p : ℝ × ℝ | 0 < p.1} := measurableSet_Ioi.preimage measurable_fst
  have hA : ∀ᵐ p ∂μ.map L, 0 < p.1 :=
    (ae_map_iff (measurable_liftedMotionEndpoint h x y).aemeasurable hP).2
      (ae_positive_radius_liftedMotionEndpoint hμ hh hxy)
  have hFix : D ∘ codePositiveLiftedEndpoint =ᵐ[μ.map L] id := by
    filter_upwards [hA] with p hp
    exact Prod.ext (codePositiveLiftedEndpoint_of_pos hp).1 (codePositiveLiftedEndpoint_of_pos hp).2
  change ((μ.map L).map codePositiveLiftedEndpoint).map D = μ.map L
  rw [Measure.map_map hD measurable_codePositiveLiftedEndpoint, Measure.map_congr hFix, Measure.map_id]

private theorem finite_positiveLiftedWienerEndpoint_tilt {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (h : ℝ) (x y : ℂ) (ξ : ℝ) {q₀ : ℝ} (hq₀ : 0 < q₀) :
    IsFiniteMeasure (radialTiltMeasure (positiveLiftedWienerEndpoint μ h x y) (liftedLaplaceWeight q₀ ξ)) := by
  letI := hμ.probability
  let M := positiveLiftedWienerEndpoint μ h x y
  have hM : M = μ.map (codePositiveLiftedEndpoint ∘ liftedMotionEndpoint h x y) :=
    Measure.map_map measurable_codePositiveLiftedEndpoint (measurable_liftedMotionEndpoint h x y)
  haveI : IsProbabilityMeasure M := by
    rw [hM]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_codePositiveLiftedEndpoint.comp (measurable_liftedMotionEndpoint h x y)).aemeasurable).2 inferInstance
  obtain ⟨K, _, hK⟩ := exists_gaussian_radial_sup_bound (abs_nonneg ξ) hq₀
  have hBound (z : PositiveLiftedEndpoint) :
      (liftedLaplaceWeight q₀ ξ z.1 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_coe_nnreal, liftedLaplaceWeight,
      Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg z.1.2.le _) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [neg_mul] using hK z.1 z.1.2.le)
  change IsFiniteMeasure (M.withDensity (fun z => (liftedLaplaceWeight q₀ ξ z.1 : ℝ≥0∞)))
  apply isFiniteMeasure_withDensity
  exact ne_of_lt ((lintegral_mono hBound).trans_lt (by simp))

private theorem integral_positiveLiftedWienerEndpoint_integer_test {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h q₀ : ℝ} (hh : 0 < h) (hq₀ : 0 < q₀) {x y : ℂ} (hxy : x ≠ y)
    (ξ : ℝ) (n : ℕ) :
    (∫ z : PositiveLiftedEndpoint, (integerRadialLaplaceTest n z.1 : ℂ) *
      Complex.exp ((↑(ξ * z.2) : ℂ) * Complex.I) ∂radialTiltMeasure
        (positiveLiftedWienerEndpoint μ h x y) (liftedLaplaceWeight q₀ ξ)) =
      (↑(∫ r, integerRadialLaplaceTest n r ∂(liftedRadialCandidate h ‖x - y‖ ξ).withDensity
        (fun r => (liftedLaplaceWeight q₀ ξ r : ℝ≥0∞))) : ℂ) := by
  let q : ℝ := q₀ + n
  have hq : 0 < q := add_pos_of_pos_of_nonneg hq₀ (Nat.cast_nonneg n)
  let L := codePositiveLiftedEndpoint ∘ liftedMotionEndpoint h x y
  have hL : Measurable L := measurable_codePositiveLiftedEndpoint.comp (measurable_liftedMotionEndpoint h x y)
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hPow : Measurable (fun z : PositiveLiftedEndpoint => (z.1 : ℝ) ^ |ξ|) :=
    (Real.continuous_rpow_const (abs_nonneg ξ)).measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have hRadialExp : Measurable (fun z : PositiveLiftedEndpoint => Real.exp (-q * (z.1 : ℝ) ^ 2)) := by fun_prop
  have hAngle : Measurable (fun z : PositiveLiftedEndpoint => Complex.exp ((↑(ξ * z.2) : ℂ) * Complex.I)) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (measurable_const.mul measurable_snd)).mul measurable_const)
  have hF : Measurable (fun z : PositiveLiftedEndpoint =>
      (↑((z.1 : ℝ) ^ |ξ| * Real.exp (-q * (z.1 : ℝ) ^ 2)) : ℂ) *
        Complex.exp ((↑(ξ * z.2) : ℂ) * Complex.I)) := (Complex.measurable_ofReal.comp (hPow.mul hRadialExp)).mul hAngle
  rw [integral_liftedLaplaceWeight_integer_test, integral_liftedRadialCandidate_integer_test hh hr hq₀]
  rw [show positiveLiftedWienerEndpoint μ h x y = μ.map L from
    Measure.map_map measurable_codePositiveLiftedEndpoint (measurable_liftedMotionEndpoint h x y),
    integral_map hL.aemeasurable hF.aestronglyMeasurable]
  have hPath : (∫ w, let W := translatedMotion h x w
      (↑(‖W 1 - y‖ ^ |ξ| * Real.exp (-(q * ‖W 1 - y‖ ^ 2))) : ℂ) *
        Complex.exp ((↑(ξ * angularIncrement W y) : ℂ) * Complex.I) ∂μ) =
      (↑(‖x - y‖ ^ |ξ| * (1 / (1 + 2 * h * q)) ^ (|ξ| + 1) *
        Real.exp (-q * ‖x - y‖ ^ 2 / (1 + 2 * h * q))) : ℂ) := by
    rw [liftedEndpoint_power_laplace_fourier_transform_explicit hμ ξ hq hh hxy]
    rw [show 1 + 2 * q * h = 1 + 2 * h * q by ring, Real.rpow_neg (by positivity), one_div,
      Real.inv_rpow (by positivity), neg_mul]
  refine (integral_congr_ae ?_).trans hPath
  filter_upwards [ae_positive_radius_liftedMotionEndpoint hμ hh hxy] with w hw
  have he := codePositiveLiftedEndpoint_of_pos hw
  change (↑(((L w).1 : ℝ) ^ |ξ| * Real.exp (-q * ((L w).1 : ℝ) ^ 2)) : ℂ) *
    Complex.exp ((↑(ξ * (L w).2) : ℂ) * Complex.I) = _
  rw [show ((L w).1 : ℝ) = ‖translatedMotion h x w 1 - y‖ from he.1,
    show (L w).2 = angularIncrement (translatedMotion h x w) y from he.2, neg_mul]

/-- On every Borel slice of a positive compact radial interval, the angular
characteristic function of the true lifted endpoint is the integrated Bessel coefficient. -/
theorem angularSlice_liftedWienerEndpoint_charFun {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y) (ξ : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) {ε M : ℝ} (hε : 0 < ε) (hSM : S ⊆ Icc ε M) :
    charFun (angularSlice (μ.map (liftedMotionEndpoint h x y)) S) ξ =
      (↑(∫ s in S, liftedRadialCoefficient h ‖x - y‖ ξ s) : ℂ) := by
  let q₀ : ℝ := 1
  let κ := liftedRadialCandidate h ‖x - y‖ ξ
  let P := positiveLiftedWienerEndpoint μ h x y
  let w := liftedLaplaceWeight q₀ ξ
  let Sₚ : Set PositiveRadius := Subtype.val ⁻¹' S
  have hSₚ : MeasurableSet Sₚ := hS.preimage measurable_subtype_coe
  have hq₀ : 0 < q₀ := by norm_num [q₀]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  haveI : IsFiniteMeasure (radialTiltMeasure P w) :=
    finite_positiveLiftedWienerEndpoint_tilt hμ h x y ξ hq₀
  haveI : IsFiniteMeasure (κ.withDensity (fun s => (w s : ℝ≥0∞))) :=
    finite_liftedRadialCandidate_tilt hh hr hq₀ ξ
  obtain ⟨A, hA, hLower⟩ := exists_liftedLaplaceWeight_radial_lower (b := M) ξ hq₀.le hε
  have hSlice := integral_fixedFrequency_radialSlice_of_tiltedIntegerTests
    (μ := P) (κ := κ) (w := w) (measurable_liftedLaplaceWeight q₀ ξ) ξ
    (integral_positiveLiftedWienerEndpoint_integer_test hμ hh hq₀ hxy ξ)
    hSₚ hA (fun s hs => hLower s (hSM hs))
  have hReal : κ.real Sₚ = ∫ s in S, liftedRadialCoefficient h ‖x - y‖ ξ s :=
    real_liftedRadialCandidate_of_positive_set hh hr ξ hS (fun _ hs => hε.trans_le (hSM hs).1)
  let D (z : PositiveLiftedEndpoint) := ((z.1 : ℝ), z.2)
  have hD : Measurable D := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hAngle : Measurable (fun z : ℝ × ℝ => Complex.exp ((↑ξ : ℂ) * (↑z.2 : ℂ) * Complex.I)) :=
    Complex.measurable_exp.comp ((measurable_const.mul (Complex.measurable_ofReal.comp measurable_snd)).mul
      measurable_const)
  rw [angularSlice_charFun, ← positiveLiftedWienerEndpoint_push_back hμ hh hxy,
    setIntegral_map (hS.preimage measurable_fst) hAngle.aestronglyMeasurable hD.aemeasurable]
  change (∫ z : PositiveLiftedEndpoint in Prod.fst ⁻¹' Sₚ,
    Complex.exp ((↑ξ : ℂ) * (↑z.2 : ℂ) * Complex.I) ∂P) = _
  simp_rw [← Complex.ofReal_mul]
  rw [hSlice, hReal]

#print axioms angularSlice_liftedWienerEndpoint_charFun

end BrownianWinding

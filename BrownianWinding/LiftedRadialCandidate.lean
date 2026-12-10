import BrownianWinding.BackwardRadialBound
import BrownianWinding.BesselRadialLaplaceCoefficient
import BrownianWinding.LiftedWeightedLaplace
import BrownianWinding.RadialSliceUntilt

namespace BrownianWinding

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The candidate Bessel coefficient in ordinary radial Lebesgue measure. -/
noncomputable def liftedRadialCoefficient (h r ξ s : ℝ) : ℝ :=
  s / h * Real.exp (-(r ^ 2 + s ^ 2) / (2 * h)) * besselIFirst |ξ| (r * s / h)

private theorem liftedRadialCoefficient_nonneg {h r s : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hs : 0 < s) (ξ : ℝ) : 0 ≤ liftedRadialCoefficient h r ξ s :=
  mul_nonneg (mul_nonneg (div_nonneg hs.le hh.le) (Real.exp_pos _).le)
    (besselIFirst_nonnegative (abs_nonneg ξ) (div_nonneg (mul_nonneg hr.le hs.le) hh.le))

private theorem measurable_liftedRadialCoefficient_subtype {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (ξ : ℝ) :
    Measurable (fun s : PositiveRadius => liftedRadialCoefficient h r ξ s) := by
  let P (s : PositiveRadius) : ℝ × ℝ := (|ξ|, r * (s : ℝ) / h)
  have hP : Measurable P := measurable_const.prodMk
    ((measurable_const.mul measurable_subtype_coe).div_const _)
  have hI := measurable_besselIFirst_nonnegativeOrder_positiveArgument.comp hP
  have hIeq : (fun p : ℝ × ℝ => if 0 ≤ p.1 ∧ 0 < p.2 then besselIFirst p.1 p.2 else 0) ∘ P =
      fun s : PositiveRadius => besselIFirst |ξ| (r * (s : ℝ) / h) := by
    funext s
    simp [P, abs_nonneg ξ, div_pos (mul_pos hr s.2) hh]
  rw [hIeq] at hI
  have hSc : Measurable (fun s : PositiveRadius => (s : ℝ) / h) := measurable_subtype_coe.div_const _
  have hGauss : Measurable (fun s : PositiveRadius => Real.exp (-(r ^ 2 + (s : ℝ) ^ 2) / (2 * h))) := by
    exact ((measurable_const.add (measurable_subtype_coe.pow_const 2)).neg.div_const _).exp
  exact (hSc.mul hGauss).mul hI

private noncomputable def positiveRadialVolume : Measure PositiveRadius :=
  (volume : Measure ℝ).comap Subtype.val

private noncomputable def liftedRadialCoefficientDensity (h r ξ : ℝ) (s : PositiveRadius) : ℝ≥0 :=
  (liftedRadialCoefficient h r ξ s).toNNReal

/-- The positive radial coefficient measure before the Laplace tilt. -/
noncomputable def liftedRadialCandidate (h r ξ : ℝ) : Measure PositiveRadius :=
  ((volume : Measure ℝ).comap (Subtype.val : PositiveRadius → ℝ)).withDensity
    (fun s => ((liftedRadialCoefficient h r ξ s).toNNReal : ℝ≥0∞))

private theorem measurable_liftedRadialCoefficientDensity {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (ξ : ℝ) :
    Measurable (liftedRadialCoefficientDensity h r ξ) :=
  (measurable_liftedRadialCoefficient_subtype hh hr ξ).real_toNNReal

private theorem coe_liftedRadialCoefficientDensity {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (ξ : ℝ)
    (s : PositiveRadius) :
    (liftedRadialCoefficientDensity h r ξ s : ℝ) = liftedRadialCoefficient h r ξ s :=
  Real.coe_toNNReal _ (liftedRadialCoefficient_nonneg hh hr s.2 ξ)

/-- Removing the density definition gives the ordinary radial integrals. -/
theorem integral_liftedRadialCandidate {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (ξ : ℝ) (f : ℝ → ℝ) :
    (∫ s : PositiveRadius, f s ∂liftedRadialCandidate h r ξ) =
      ∫ s in Ioi (0 : ℝ), liftedRadialCoefficient h r ξ s * f s := by
  change (∫ s : PositiveRadius, f s ∂positiveRadialVolume.withDensity
      (fun s => (liftedRadialCoefficientDensity h r ξ s : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul (measurable_liftedRadialCoefficientDensity hh hr ξ)]
  simp_rw [NNReal.smul_def, smul_eq_mul, coe_liftedRadialCoefficientDensity hh hr ξ]
  exact integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
    measurableSet_Ioi (fun s => liftedRadialCoefficient h r ξ s * f s)

/-- The zero integer test of the tilted candidate has a strictly positive
Bochner integral, which yields the needed integrability and finite mass. -/
theorem finite_liftedRadialCandidate_tilt {h r q₀ : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hq₀ : 0 < q₀) (ξ : ℝ) :
    IsFiniteMeasure ((liftedRadialCandidate h r ξ).withDensity
      (fun s => (liftedLaplaceWeight q₀ ξ s : ℝ≥0∞))) := by
  let f (s : ℝ) := s ^ |ξ| * Real.exp (-(q₀ * s ^ 2)) * liftedRadialCoefficient h r ξ s
  have hEval : (∫ s in Ioi (0 : ℝ), f s) =
      r ^ |ξ| * (1 / (1 + 2 * h * q₀)) ^ (|ξ| + 1) *
        Real.exp (-q₀ * r ^ 2 / (1 + 2 * h * q₀)) :=
    integral_besselRadial_backward_test hh hr hq₀ (abs_nonneg ξ)
  have hPos : 0 < ∫ s in Ioi (0 : ℝ), f s := by rw [hEval]; positivity
  have hInt : IntegrableOn f (Ioi 0) := by
    by_contra hn
    exact hPos.ne' (integral_undef hn)
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun s hs =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
        (liftedRadialCoefficient_nonneg hh hr hs ξ))
  have hFin := (hasFiniteIntegral_iff_ofReal hNonneg).1 hInt.2
  let g := liftedRadialCoefficientDensity h r ξ
  let w := liftedLaplaceWeight q₀ ξ
  have hg : Measurable g := measurable_liftedRadialCoefficientDensity hh hr ξ
  have hw : Measurable w := measurable_liftedLaplaceWeight q₀ ξ
  change IsFiniteMeasure ((positiveRadialVolume.withDensity (fun s => (g s : ℝ≥0∞))).withDensity
    (fun s => (w s : ℝ≥0∞)))
  rw [← withDensity_mul positiveRadialVolume hg.coe_nnreal_ennreal hw.coe_nnreal_ennreal]
  refine isFiniteMeasure_withDensity (lt_top_iff_ne_top.mp ?_)
  have hEq (s : PositiveRadius) : (g s : ℝ≥0∞) * (w s : ℝ≥0∞) = ENNReal.ofReal (f s) := by
    have hwReal : (w s : ℝ) = (s : ℝ) ^ |ξ| * Real.exp (-(q₀ * (s : ℝ) ^ 2)) := by
      have hTilt : (w s : ℝ) = (s : ℝ) ^ |ξ| * Real.exp (-q₀ * (s : ℝ) ^ 2) :=
        Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg s.2.le _) (Real.exp_pos _).le)
      simpa only [neg_mul] using hTilt
    calc
      _ = ENNReal.ofReal ((g s : ℝ) * (w s : ℝ)) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg (g s)), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]
      _ = _ := by
        apply congrArg ENNReal.ofReal
        rw [show (g s : ℝ) = liftedRadialCoefficient h r ξ s from
          coe_liftedRadialCoefficientDensity hh hr ξ s, hwReal]
        exact mul_comm _ _
  simp_rw [Pi.mul_apply, hEq]
  change (∫⁻ s : PositiveRadius, ENNReal.ofReal (f s) ∂((volume : Measure ℝ).comap Subtype.val)) < ∞
  rw [lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
    measurableSet_Ioi (fun s => ENNReal.ofReal (f s))]
  exact hFin

/-- The candidate tilted integer tests agree with its physical radial
Fourier–Laplace coefficient at the rate `q₀+n`. -/
theorem integral_liftedRadialCandidate_integer_test {h r q₀ : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hq₀ : 0 < q₀) (ξ : ℝ) (n : ℕ) :
    (∫ s, integerRadialLaplaceTest n s ∂(liftedRadialCandidate h r ξ).withDensity
      (fun s => (liftedLaplaceWeight q₀ ξ s : ℝ≥0∞))) =
      r ^ |ξ| * (1 / (1 + 2 * h * (q₀ + n))) ^ (|ξ| + 1) *
        Real.exp (-(q₀ + n) * r ^ 2 / (1 + 2 * h * (q₀ + n))) := by
  rw [integral_withDensity_eq_integral_smul (measurable_liftedLaplaceWeight q₀ ξ)]
  have hEq (s : PositiveRadius) :
      liftedLaplaceWeight q₀ ξ s • integerRadialLaplaceTest n s =
        (s : ℝ) ^ |ξ| * Real.exp (-((q₀ + n) * (s : ℝ) ^ 2)) := by
    rw [NNReal.smul_def, smul_eq_mul, liftedLaplaceWeight,
      Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg s.2.le _) (Real.exp_pos _).le),
      integerRadialLaplaceTest, mul_assoc, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hEq]
  calc
    _ = ∫ s in Ioi (0 : ℝ), liftedRadialCoefficient h r ξ s *
          (s ^ |ξ| * Real.exp (-((q₀ + n) * s ^ 2))) :=
      integral_liftedRadialCandidate hh hr ξ
        (fun s : ℝ => s ^ |ξ| * Real.exp (-((q₀ + n) * s ^ 2)))
    _ = ∫ s in Ioi (0 : ℝ), s ^ |ξ| * Real.exp (-((q₀ + n) * s ^ 2)) *
          liftedRadialCoefficient h r ξ s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      exact mul_comm _ _
    _ = _ := integral_besselRadial_backward_test hh hr (add_pos_of_pos_of_nonneg hq₀ (Nat.cast_nonneg n)) (abs_nonneg _)

/-- Candidate mass on a Borel set of positive radii is the ordinary radial integral. -/
theorem real_liftedRadialCandidate_of_positive_set {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (ξ : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) (hSpos : S ⊆ Ioi (0 : ℝ)) :
    (liftedRadialCandidate h r ξ).real (Subtype.val ⁻¹' S) = ∫ s in S, liftedRadialCoefficient h r ξ s := by
  let A : Set PositiveRadius := Subtype.val ⁻¹' S
  have hA : MeasurableSet A := hS.preimage measurable_subtype_coe
  have hEq : A.indicator (fun _ : PositiveRadius => (1 : ℝ)) =
      fun s : PositiveRadius => S.indicator (fun _ : ℝ => (1 : ℝ)) (s : ℝ) := by
    funext s
    by_cases hs : (s : ℝ) ∈ S <;> simp [A, hs]
  change (liftedRadialCandidate h r ξ).real A = _
  calc
    _ = ∫ s : PositiveRadius, S.indicator (fun _ : ℝ => (1 : ℝ)) s ∂liftedRadialCandidate h r ξ := by
      rw [← hEq, integral_indicator_const _ hA, smul_eq_mul, mul_one]
    _ = ∫ s in Ioi (0 : ℝ), liftedRadialCoefficient h r ξ s * S.indicator (fun _ : ℝ => (1 : ℝ)) s :=
      integral_liftedRadialCandidate hh hr ξ _
    _ = ∫ s in Ioi (0 : ℝ), S.indicator (liftedRadialCoefficient h r ξ) s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      by_cases hs : s ∈ S <;> simp [hs]
    _ = _ := by rw [integral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.mpr hSpos]

#print axioms finite_liftedRadialCandidate_tilt
#print axioms integral_liftedRadialCandidate_integer_test
#print axioms real_liftedRadialCandidate_of_positive_set

end BrownianWinding

import BrownianWinding.JointAngularLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The positive tilt that changes the backward tests at `q₀+n` into integer Laplace tests. -/
noncomputable def liftedLaplaceWeight (q₀ ξ : ℝ) (r : PositiveRadius) : ℝ≥0 :=
  (((r : ℝ) ^ |ξ|) * Real.exp (-q₀ * (r : ℝ) ^ 2)).toNNReal

theorem measurable_liftedLaplaceWeight (q₀ ξ : ℝ) : Measurable (liftedLaplaceWeight q₀ ξ) := by
  have hPow : Continuous (fun r : PositiveRadius => (r : ℝ) ^ |ξ|) :=
    continuous_subtype_val.rpow_const (fun r => Or.inl r.2.ne')
  have hExp : Continuous (fun r : PositiveRadius => Real.exp (-q₀ * (r : ℝ) ^ 2)) := by fun_prop
  exact (hPow.mul hExp).measurable.real_toNNReal

theorem liftedLaplaceWeight_ne_zero (q₀ ξ : ℝ) (r : PositiveRadius) : liftedLaplaceWeight q₀ ξ r ≠ 0 := by
  have h : 0 < (r : ℝ) ^ |ξ| * Real.exp (-q₀ * (r : ℝ) ^ 2) :=
    mul_pos (Real.rpow_pos_of_pos r.2 _) (Real.exp_pos _)
  have hr : (liftedLaplaceWeight q₀ ξ r : ℝ) = (r : ℝ) ^ |ξ| * Real.exp (-q₀ * (r : ℝ) ^ 2) :=
    Real.coe_toNNReal _ h.le
  exact fun hzero => h.ne' (by simpa [hzero] using hr.symm)

/-- Identifies each abstract integer test exactly with the physical backward
test at `q₀+n` and angular frequency `ξ`. -/
theorem integral_liftedLaplaceWeight_integer_test (μ : Measure PositiveLiftedEndpoint)
    (q₀ ξ : ℝ) (n : ℕ) :
    (∫ z : PositiveLiftedEndpoint, (integerRadialLaplaceTest n z.1 : ℂ) *
      Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I) ∂radialTiltMeasure μ (liftedLaplaceWeight q₀ ξ)) =
    ∫ z : PositiveLiftedEndpoint, ((((z.1 : ℝ) ^ |ξ|) *
      Real.exp (-(q₀ + (n : ℝ)) * (z.1 : ℝ) ^ 2) : ℝ) : ℂ) *
      Complex.exp (((ξ * z.2 : ℝ) : ℂ) * Complex.I) ∂μ := by
  unfold radialTiltMeasure
  have hWeight : Measurable (fun z : PositiveLiftedEndpoint => liftedLaplaceWeight q₀ ξ z.1) :=
    (measurable_liftedLaplaceWeight q₀ ξ).comp measurable_fst
  rw [integral_withDensity_eq_integral_smul hWeight]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hPowPos := Real.rpow_pos_of_pos z.1.2 |ξ|
  have hTilt : (liftedLaplaceWeight q₀ ξ z.1 : ℝ) =
      (z.1 : ℝ) ^ |ξ| * Real.exp (-q₀ * (z.1 : ℝ) ^ 2) :=
    Real.coe_toNNReal _ (mul_nonneg hPowPos.le (Real.exp_pos _).le)
  have hExp : Real.exp (-q₀ * (z.1 : ℝ) ^ 2) * integerRadialLaplaceTest n z.1 =
      Real.exp (-(q₀ + (n : ℝ)) * (z.1 : ℝ) ^ 2) := by
    rw [integerRadialLaplaceTest, ← Real.exp_add]
    congr 1
    ring
  dsimp only
  simp only [NNReal.smul_def, Complex.real_smul, hTilt, ← mul_assoc, ← Complex.ofReal_mul]
  rw [mul_assoc ((z.1 : ℝ) ^ |ξ|), hExp]

/-- Move the positive-radius part of the endpoint law to the subtype used
by the Laplace uniqueness theorem. The fallback is outside that law's support. -/
noncomputable def codePositiveLiftedEndpoint (z : ℝ × ℝ) : PositiveLiftedEndpoint :=
  (⟨if 0 < z.1 then z.1 else 1, by by_cases h : 0 < z.1 <;> simp [h]⟩, z.2)

theorem measurable_codePositiveLiftedEndpoint : Measurable codePositiveLiftedEndpoint := by
  have h : Measurable (fun z : ℝ × ℝ => if 0 < z.1 then z.1 else 1) :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_fst) measurable_fst measurable_const
  have hRadius : Measurable (fun z : ℝ × ℝ => (codePositiveLiftedEndpoint z).1) := by
    exact h.subtype_mk
  exact hRadius.prodMk measurable_snd

/-- The endpoint coding preserves both coordinates on the positive-radius region. -/
theorem codePositiveLiftedEndpoint_of_pos {p : ℝ × ℝ} (hp : 0 < p.1) :
    ((codePositiveLiftedEndpoint p).1 : ℝ) = p.1 ∧ (codePositiveLiftedEndpoint p).2 = p.2 := by
  simp [codePositiveLiftedEndpoint, hp]

/-- Equality after coding positive radii implies equality of the original
joint laws when both already give full measure to positive radii. -/
theorem measure_eq_of_positiveLiftedEndpoint_map {μ ν : Measure (ℝ × ℝ)}
    (hμ : ∀ᵐ z ∂μ, 0 < z.1) (hν : ∀ᵐ z ∂ν, 0 < z.1)
    (h : μ.map codePositiveLiftedEndpoint = ν.map codePositiveLiftedEndpoint) : μ = ν := by
  let D (z : PositiveLiftedEndpoint) : ℝ × ℝ := ((z.1 : ℝ), z.2)
  have hD : Measurable D := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hBack (ρ : Measure (ℝ × ℝ)) (hρ : ∀ᵐ z ∂ρ, 0 < z.1) :
      Measure.map D (Measure.map codePositiveLiftedEndpoint ρ) = ρ := by
    have hAE : D ∘ codePositiveLiftedEndpoint =ᵐ[ρ] id := by
      filter_upwards [hρ] with z hz
      obtain ⟨hRadius, hAngle⟩ := codePositiveLiftedEndpoint_of_pos hz
      exact Prod.ext hRadius hAngle
    rw [Measure.map_map hD measurable_codePositiveLiftedEndpoint, Measure.map_congr hAE, Measure.map_id]
  calc
    _ = Measure.map D (Measure.map codePositiveLiftedEndpoint μ) := (hBack μ hμ).symm
    _ = Measure.map D (Measure.map codePositiveLiftedEndpoint ν) := by rw [h]
    _ = _ := hBack ν hν

end BrownianWinding

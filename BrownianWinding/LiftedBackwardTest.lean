import BrownianWinding.BackwardRadialBound
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace BrownianWinding

open MeasureTheory Set

/-- The complex backward test at physical time, centered position and lifted angle. -/
noncomputable def liftedBackwardTest (ξ q T : ℝ) (p : ℝ × ℂ × ℝ) : ℂ :=
  (↑(‖p.2.1‖ ^ |ξ| * squaredBesselLaplaceTest (2 * (|ξ| + 1)) q T p.1 (‖p.2.1‖ ^ 2)) : ℂ) *
    Complex.exp ((↑(ξ * p.2.2) : ℂ) * Complex.I)

theorem measurable_liftedBackwardTest (ξ q T : ℝ) : Measurable (liftedBackwardTest ξ q T) := by
  let P := ℝ × ℂ × ℝ
  have hz : Measurable (fun p : P => p.2.1) := measurable_fst.comp measurable_snd
  have hθ : Measurable (fun p : P => p.2.2) := measurable_snd.comp measurable_snd
  have hRadius : Measurable (fun p : P => ‖p.2.1‖ ^ |ξ|) :=
    (Real.continuous_rpow_const (abs_nonneg ξ)).measurable.comp hz.norm
  have hA : Measurable (fun p : P => laplaceDenom q T p.1) := by
    unfold laplaceDenom
    exact measurable_const.add (measurable_const.mul (measurable_const.sub measurable_fst))
  have hLaplace : Measurable (fun p : P =>
      squaredBesselLaplaceTest (2 * (|ξ| + 1)) q T p.1 (‖p.2.1‖ ^ 2)) := by
    unfold squaredBesselLaplaceTest
    exact ((measurable_const.mul (Real.measurable_log.comp hA)).sub
      ((measurable_const.mul (hz.norm.pow_const 2)).div hA)).exp
  have hPhase : Measurable (fun p : P => Complex.exp ((↑(ξ * p.2.2) : ℂ) * Complex.I)) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (measurable_const.mul hθ)).mul measurable_const)
  exact (Complex.measurable_ofReal.comp (hRadius.mul hLaplace)).mul hPhase

theorem norm_liftedBackwardTest (ξ q T t : ℝ) (z : ℂ) (θ : ℝ) :
    ‖liftedBackwardTest ξ q T (t, z, θ)‖ =
      ‖z‖ ^ |ξ| * squaredBesselLaplaceTest (2 * (|ξ| + 1)) q T t (‖z‖ ^ 2) := by
  have hLap : 0 ≤ squaredBesselLaplaceTest (2 * (|ξ| + 1)) q T t (‖z‖ ^ 2) := by
    unfold squaredBesselLaplaceTest
    exact (Real.exp_pos _).le
  have hPhase : ‖Complex.exp ((↑(ξ * θ) : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  unfold liftedBackwardTest
  rw [norm_mul, hPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hLap)]

theorem exists_liftedBackwardTest_bound (ξ : ℝ) {q T : ℝ} (hq : 0 < q) (hT : 0 ≤ T) :
    ∃ K ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ (z : ℂ) (θ : ℝ), ‖liftedBackwardTest ξ q T (t, z, θ)‖ ≤ K := by
  obtain ⟨K, hK, hBound⟩ := exists_backward_laplace_radial_bound (abs_nonneg ξ) hq hT
  exact ⟨K, hK, fun t ht z θ => by rw [norm_liftedBackwardTest]; exact hBound t ht ‖z‖ (norm_nonneg _)⟩

/-- Advancing the accumulated angle multiplies the centered chart test by a unit phase. -/
theorem liftedBackwardTest_angle_add (ξ q T t : ℝ) (z : ℂ) (θ φ : ℝ) :
    liftedBackwardTest ξ q T (t, z, θ + φ) =
      Complex.exp ((↑(ξ * θ) : ℂ) * Complex.I) * liftedBackwardTest ξ q T (t, z, φ) := by
  have hPhase : Complex.exp ((↑(ξ * (θ + φ)) : ℂ) * Complex.I) =
      Complex.exp ((↑(ξ * θ) : ℂ) * Complex.I) * Complex.exp ((↑(ξ * φ) : ℂ) * Complex.I) := by
    rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp only [liftedBackwardTest, hPhase]
  ring

end BrownianWinding

#print axioms BrownianWinding.exists_liftedBackwardTest_bound

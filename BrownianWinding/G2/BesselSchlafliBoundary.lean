import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def schlafliCircleIntegrand (u ν θ : ℝ) : ℝ :=
  (u ^ 2 * Real.cos θ ^ 2 + u * Real.cos θ - u ^ 2 - ν ^ 2) *
    Real.exp (u * Real.cos θ) * Real.cos (ν * θ)

private noncomputable def schlafliCircleBoundary (u ν θ : ℝ) : ℝ :=
  Real.exp (u * Real.cos θ) *
    (u * Real.sin θ * Real.cos (ν * θ) - ν * Real.sin (ν * θ))

private theorem schlafliCircleBoundary_derivative (u ν θ : ℝ) :
    HasDerivAt (schlafliCircleBoundary u ν) (schlafliCircleIntegrand u ν θ) θ := by
  have he := ((Real.hasDerivAt_cos θ).const_mul u).exp
  have hν : HasDerivAt (fun s : ℝ => ν * s) ν θ := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id θ).const_mul ν
  have hcos : HasDerivAt (fun θ => Real.cos (ν * θ)) (-Real.sin (ν * θ) * ν) θ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (ν * θ)).comp θ hν
  have hsin : HasDerivAt (fun θ => Real.sin (ν * θ)) (Real.cos (ν * θ) * ν) θ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ν * θ)).comp θ hν
  have h := he.mul ((((Real.hasDerivAt_sin θ).const_mul u).mul hcos).sub (hsin.const_mul ν))
  have hBoundary : HasDerivAt (schlafliCircleBoundary u ν) _ θ :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine hBoundary.congr_deriv ?_
  unfold schlafliCircleIntegrand
  simp only [Pi.sub_apply, Pi.mul_apply]
  have htrig := Real.sin_sq_add_cos_sq θ
  linear_combination -(u ^ 2 * Real.exp (u * Real.cos θ) * Real.cos (ν * θ)) * htrig

/-- The modified Bessel differential operator on the circular term reduces
to the sine boundary term at π. -/
theorem integral_schlafliCircle_operator (u ν : ℝ) :
    (∫ θ in 0..Real.pi,
      (u ^ 2 * Real.cos θ ^ 2 + u * Real.cos θ - u ^ 2 - ν ^ 2) *
        Real.exp (u * Real.cos θ) * Real.cos (ν * θ)) =
      -(ν * Real.sin (Real.pi * ν) * Real.exp (-u)) := by
  have hi : Continuous (schlafliCircleIntegrand u ν) := by unfold schlafliCircleIntegrand; fun_prop
  change (∫ θ in 0..Real.pi, schlafliCircleIntegrand u ν θ) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => schlafliCircleBoundary_derivative u ν θ) (hi.intervalIntegrable _ _)]
  simp only [schlafliCircleBoundary, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero,
    mul_neg, mul_one, mul_zero, zero_mul, sub_zero, zero_sub]
  rw [mul_comm ν Real.pi]
  ring

private noncomputable def schlafliRayIntegrand (u ν t : ℝ) : ℝ :=
  (u ^ 2 * Real.cosh t ^ 2 - u * Real.cosh t - u ^ 2 - ν ^ 2) *
    Real.exp (-u * Real.cosh t - ν * t)

private noncomputable def schlafliRayBoundary (u ν t : ℝ) : ℝ :=
  -u * Real.sinh t * Real.exp (-u * Real.cosh t - ν * t) +
    ν * Real.exp (-u * Real.cosh t - ν * t)

private theorem schlafliRayBoundary_derivative (u ν t : ℝ) :
    HasDerivAt (schlafliRayBoundary u ν) (schlafliRayIntegrand u ν t) t := by
  have hexp := ((((Real.hasDerivAt_cosh t).const_mul (-u)).sub
    ((hasDerivAt_id t).const_mul ν))).exp
  have h := (((Real.hasDerivAt_sinh t).const_mul (-u)).mul hexp).add (hexp.const_mul ν)
  have hBoundary : HasDerivAt (schlafliRayBoundary u ν) _ t :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine hBoundary.congr_deriv ?_
  unfold schlafliRayIntegrand
  simp only [Pi.sub_apply, id_eq, mul_one]
  have htrig := Real.cosh_sq_sub_sinh_sq t
  linear_combination -(u ^ 2 * Real.exp (-u * Real.cosh t - ν * t)) * htrig

/-- The endpoint identity on the finite part of the hyperbolic ray. -/
theorem integral_schlafliRay_operator_interval (u ν b : ℝ) :
    (∫ t in 0..b,
      (u ^ 2 * Real.cosh t ^ 2 - u * Real.cosh t - u ^ 2 - ν ^ 2) *
        Real.exp (-u * Real.cosh t - ν * t)) =
      (-u * Real.sinh b + ν) * Real.exp (-u * Real.cosh b - ν * b) - ν * Real.exp (-u) := by
  have hi : Continuous (schlafliRayIntegrand u ν) := by unfold schlafliRayIntegrand; fun_prop
  change (∫ t in 0..b, schlafliRayIntegrand u ν t) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => schlafliRayBoundary_derivative u ν t) (hi.intervalIntegrable _ _)]
  simp only [schlafliRayBoundary, Real.sinh_zero, Real.cosh_zero, mul_zero, mul_one, sub_zero]
  ring

private theorem pow_mul_negative_exp_le {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) (n : ℕ) :
    y ^ n * Real.exp (-u * y) ≤ (n.factorial : ℝ) / u ^ n := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hu' : 0 < u ^ n := pow_pos hu _
  have H := Real.pow_div_factorial_le_exp (u * y) (mul_nonneg hu.le hy) n
  rw [mul_pow, div_le_iff₀ hf] at H
  apply (le_div_iff₀ hu').2
  calc
    _ = (u ^ n * y ^ n) * Real.exp (-u * y) := by ring
    _ ≤ (Real.exp (u * y) * (n.factorial : ℝ)) * Real.exp (-u * y) :=
      mul_le_mul_of_nonneg_right H (Real.exp_pos _).le
    _ = _ := by rw [mul_right_comm, ← Real.exp_add]; simp [neg_mul]

private theorem bound_schlafliRayIntegrand {u ν : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖schlafliRayIntegrand u ν t‖ ≤ (3 + u ^ 2 + ν ^ 2) * Real.exp (-ν * t) := by
  let y := Real.cosh t
  have hy : 0 ≤ y := (Real.cosh_pos t).le
  have h₀ := pow_mul_negative_exp_le hu hy 0
  have h₁ := pow_mul_negative_exp_le hu hy 1
  have h₂ := pow_mul_negative_exp_le hu hy 2
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, div_one] at h₀
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h₁
  have hs₁ : u * (y * Real.exp (-u * y)) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left h₁ hu.le).trans_eq (by field_simp [hu.ne'])
  have hs₂ : u ^ 2 * (y ^ 2 * Real.exp (-u * y)) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg u)).trans_eq ?_
    norm_num [Nat.factorial]
    field_simp [hu.ne']
  have hPoly : |u ^ 2 * y ^ 2 - u * y - u ^ 2 - ν ^ 2| ≤
      u ^ 2 * y ^ 2 + u * y + u ^ 2 + ν ^ 2 := by
    have p := abs_sub_le (u ^ 2 * y ^ 2) 0 (u * y)
    have q := abs_sub_le (u ^ 2 * y ^ 2 - u * y) 0 (u ^ 2)
    have r := abs_sub_le (u ^ 2 * y ^ 2 - u * y - u ^ 2) 0 (ν ^ 2)
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hu.le hy),
      abs_of_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg y)), abs_of_nonneg (sq_nonneg u),
      abs_of_nonneg (sq_nonneg ν)] at p q r
    linarith only [p, q, r]
  change ‖(u ^ 2 * y ^ 2 - u * y - u ^ 2 - ν ^ 2) * Real.exp (-u * y - ν * t)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show -u * y - ν * t = -u * y + -ν * t by ring, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right hPoly (Real.exp_pos _).le).trans ?_
  rw [add_mul, add_mul, add_mul]
  have hU := mul_le_mul_of_nonneg_left h₀ (sq_nonneg u)
  have hN := mul_le_mul_of_nonneg_left h₀ (sq_nonneg ν)
  linarith only [show (u ^ 2 * y ^ 2) * Real.exp (-u * y) ≤ 2 by rwa [mul_assoc],
    show (u * y) * Real.exp (-u * y) ≤ 1 by rwa [mul_assoc], hU, hN]

private theorem bound_schlafliRayBoundary {u ν : ℝ} (hu : 0 < u) (hν : 0 < ν) (t : ℝ) :
    ‖schlafliRayBoundary u ν t‖ ≤ (1 + ν) * Real.exp (-ν * t) := by
  have hy : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
  have h₀ := pow_mul_negative_exp_le hu hy 0
  have h₁ := pow_mul_negative_exp_le hu hy 1
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, div_one] at h₀
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h₁
  have hAbs : |Real.sinh t| ≤ Real.cosh t := by
    apply abs_le.mpr
    constructor <;> linarith [Real.cosh_sub_sinh t, Real.cosh_add_sinh t,
      Real.exp_pos t, Real.exp_pos (-t)]
  have hS : u * |Real.sinh t| * Real.exp (-u * Real.cosh t) ≤ 1 := by
    calc
      _ ≤ u * (Real.cosh t * Real.exp (-u * Real.cosh t)) := by rw [mul_assoc]; gcongr
      _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ hu.le).trans_eq (by field_simp [hu.ne'])
  have hN : ν * Real.exp (-u * Real.cosh t) ≤ ν := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h₀ hν.le
  unfold schlafliRayBoundary
  rw [← add_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show -u * Real.cosh t - ν * t = -u * Real.cosh t + -ν * t by ring,
    Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hTriangle : |-u * Real.sinh t + ν| ≤ u * |Real.sinh t| + ν := by
    simpa [abs_mul, abs_of_nonneg hu.le, abs_of_nonneg hν.le] using abs_add_le (-u * Real.sinh t) ν
  refine (mul_le_mul_of_nonneg_right hTriangle (Real.exp_pos _).le).trans ?_
  rw [add_mul]
  exact add_le_add hS hN

/-- The hyperbolic term has the matching boundary contribution at zero. -/
theorem integral_schlafliRay_operator {u ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    (∫ t in Ioi (0 : ℝ),
      (u ^ 2 * Real.cosh t ^ 2 - u * Real.cosh t - u ^ 2 - ν ^ 2) *
        Real.exp (-u * Real.cosh t - ν * t)) = -ν * Real.exp (-u) := by
  have hi : IntegrableOn (schlafliRayIntegrand u ν) (Ioi 0) := by
    have hd := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).const_mul (3 + u ^ 2 + ν ^ 2)
    apply hd.mono' (by unfold schlafliRayIntegrand; fun_prop)
    exact ae_of_all _ (bound_schlafliRayIntegrand hu)
  have hInf : Tendsto (fun b : ℝ => b) atTop atTop := tendsto_id
  have hApprox := intervalIntegral_tendsto_integral_Ioi 0 hi hInf
  have hLinear : Tendsto (fun t : ℝ => -ν * t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hν)).2 hInf
  have hDecay : Tendsto (fun t : ℝ => Real.exp (-ν * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hLinear
  have hB : Tendsto (schlafliRayBoundary u ν) atTop (𝓝 0) :=
    squeeze_zero_norm (bound_schlafliRayBoundary hu hν) (by simpa using hDecay.const_mul (1 + ν))
  have hFTC : (fun b => ∫ t in 0..b, schlafliRayIntegrand u ν t) =
      fun b => schlafliRayBoundary u ν b - ν * Real.exp (-u) := by
    funext b
    unfold schlafliRayIntegrand
    rw [integral_schlafliRay_operator_interval]
    unfold schlafliRayBoundary
    ring
  rw [hFTC] at hApprox
  simpa only [schlafliRayIntegrand, zero_sub, neg_mul] using
    tendsto_nhds_unique hApprox (hB.sub_const (ν * Real.exp (-u)))

end BrownianWinding

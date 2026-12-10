import BrownianWinding.YorDampedSineTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set Filter
open scoped Topology

theorem integrableOn_negative_cosh_exp {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s : ℝ => Real.exp (-u * Real.cosh s)) (Ioi 0) := by
  have hRate : -u / 2 < 0 := by linarith
  refine (integrableOn_exp_mul_Ioi hRate 0).mono' (by fun_prop) ?_
  apply (ae_restrict_iff' measurableSet_Ioi).2
  refine ae_of_all _ fun s _ => ?_
  have hcosh : s / 2 ≤ Real.cosh s := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp s, Real.exp_pos (-s)]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonpos_left hcosh (neg_nonpos.mpr hu.le)]

noncomputable def abelRayResolvent (θ ε s : ℝ) : ℝ :=
  (Real.pi - θ) / ((Real.pi - θ) ^ 2 + (ε + s) ^ 2) +
    (Real.pi + θ) / ((Real.pi + θ) ^ 2 + (ε + s) ^ 2)

/-- Abel regularization of the ray term gives two shifted Cauchy resolvents. -/
theorem integral_schlafliRay_with_abel_damping {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (θ : ℝ) :
    IntegrableOn (fun a : ℝ => Real.exp (-ε * a) * Real.sin (Real.pi * a) * Real.cos (θ * a) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t - a * t))) (Ioi 0) ∧
    (∫ a in Ioi (0 : ℝ), Real.exp (-ε * a) * Real.sin (Real.pi * a) * Real.cos (θ * a) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t - a * t))) =
      (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * abelRayResolvent θ ε t := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (a t : ℝ) := Real.exp (-ε * a) * Real.sin (Real.pi * a) * Real.cos (θ * a) *
    Real.exp (-u * Real.cosh t - a * t)
  have hFreq : Integrable (fun a : ℝ => Real.exp (-ε * a)) μ :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0
  have hRay : Integrable (fun t : ℝ => Real.exp (-u * Real.cosh t)) μ :=
    integrableOn_negative_cosh_exp hu
  have hD : Integrable (fun p : ℝ × ℝ => Real.exp (-ε * p.1) * Real.exp (-u * Real.cosh p.2))
      (μ.prod μ) := hFreq.mul_prod hRay
  have hF : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine hD.mono' (by dsimp [Function.uncurry, F]; fun_prop) ?_
    have hPos : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 < p.1 ∧ 0 < p.2 := by
      have h : ∀ᵐ a ∂μ, 0 < a := ae_restrict_mem measurableSet_Ioi
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae h,
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae h] with p h₁ h₂
      exact ⟨h₁,h₂⟩
    filter_upwards [hPos] with p hp
    have hExp : Real.exp (-u * Real.cosh p.2 - p.1 * p.2) ≤ Real.exp (-u * Real.cosh p.2) :=
      Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hp.1.le hp.2.le))
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-ε * p.1) * 1 * 1 * Real.exp (-u * Real.cosh p.2) := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le)
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
          hExp (Real.exp_pos _).le (by positivity)
      _ = _ := by simp
  change Integrable (fun a => Real.exp (-ε * a) * Real.sin (Real.pi * a) * Real.cos (θ * a) *
    (∫ t, Real.exp (-u * Real.cosh t - a * t) ∂μ)) μ ∧
    (∫ a, Real.exp (-ε * a) * Real.sin (Real.pi * a) * Real.cos (θ * a) *
    (∫ t, Real.exp (-u * Real.cosh t - a * t) ∂μ) ∂μ) = _
  have hPoint (a : ℝ) : (∫ t, F a t ∂μ) = Real.exp (-ε * a) * Real.sin (Real.pi * a) *
      Real.cos (θ * a) * (∫ t, Real.exp (-u * Real.cosh t - a * t) ∂μ) := by
    simp_rw [F, integral_const_mul]
  refine ⟨hF.integral_prod_left.congr (ae_of_all _ hPoint), ?_⟩
  calc
    _ = ∫ a, ∫ t, F a t ∂μ ∂μ := by simp_rw [hPoint]
    _ = ∫ t, ∫ a, F a t ∂μ ∂μ := integral_integral_swap hF
    _ = _ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
      have hRate : 0 < ε + t := add_pos hε ht
      have hPoint (a : ℝ) : F a t = Real.exp (-u * Real.cosh t) *
          (Real.exp (-(ε + t) * a) * Real.sin (Real.pi * a) * Real.cos (θ * a)) := by
        dsimp [F]
        rw [sub_eq_add_neg, Real.exp_add,
          show -(ε + t) * a = -ε * a + -(a * t) by ring, Real.exp_add]
        ring
      simp_rw [hPoint]
      rw [integral_const_mul, yor_damped_sine_transform hRate]
      unfold abelRayResolvent
      ring

/-- The exterior angular hypothesis makes both ray resolvents uniformly
bounded as the positive Abel parameter is removed. -/
theorem tendsto_integral_abelRay_undamped {u θ : ℝ} (hu : 0 < u) (hθ : Real.pi < |θ|) :
    Tendsto (fun n : ℕ => ∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) *
      abelRayResolvent θ (1 / ((n : ℝ) + 1)) t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * abelRayResolvent θ 0 t)) := by
  let a := Real.pi - θ
  let b := Real.pi + θ
  let η (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : a ≠ 0 := by
    intro h
    change Real.pi - θ = 0 at h
    have hEq : θ = Real.pi := by linarith only [h]
    rw [hEq, abs_of_nonneg Real.pi_nonneg] at hθ
    exact lt_irrefl _ hθ
  have hb : b ≠ 0 := by
    intro h
    change Real.pi + θ = 0 at h
    have hEq : θ = -Real.pi := by linarith only [h]
    rw [hEq, abs_neg, abs_of_nonneg Real.pi_nonneg] at hθ
    exact lt_irrefl _ hθ
  let D := |a| / a ^ 2 + |b| / b ^ 2
  have hBound (c : ℝ) (hc : c ≠ 0) (s : ℝ) : |c / (c ^ 2 + s ^ 2)| ≤ |c| / c ^ 2 := by
    rw [abs_div, abs_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg s))]
    exact div_le_div_of_nonneg_left (abs_nonneg c) (sq_pos_of_ne_zero hc)
      (le_add_of_nonneg_right (sq_nonneg s))
  apply tendsto_integral_of_dominated_convergence (fun t => D * Real.exp (-u * Real.cosh t))
  · intro n
    unfold abelRayResolvent
    apply Measurable.aestronglyMeasurable
    fun_prop
  · exact (integrableOn_negative_cosh_exp hu).const_mul D
  · intro n
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm D]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      unfold D abelRayResolvent
      exact (abs_add_le _ _).trans (add_le_add (hBound a ha _) (hBound b hb _))
  · exact ae_of_all _ fun t => by
      have hTerm (c : ℝ) (hc : c ≠ 0) :
          Tendsto (fun n => c / (c ^ 2 + (η n + t) ^ 2)) atTop (𝓝 (c / (c ^ 2 + (0 + t) ^ 2))) := by
        exact tendsto_const_nhds.div (tendsto_const_nhds.add (hη.add_const t |>.pow 2))
          (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg _)).ne'
      exact ((hTerm a ha).add (hTerm b hb)).const_mul (Real.exp (-u * Real.cosh t))

end BrownianWinding

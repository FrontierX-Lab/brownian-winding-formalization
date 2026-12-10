import BrownianWinding.LoopKernelIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set Filter
open scoped ENNReal Topology

private theorem integrableOn_dampedCos {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IntegrableOn (fun ν => Real.exp (-a * ν) * Real.cos (s * ν)) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono' (by fun_prop) ?_
  exact ae_of_all _ fun ν => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (s * ν)) (Real.exp_pos _).le

/-- The damped product of two cosine frequencies is a pair of Poisson kernels. -/
theorem integral_damped_cos_product {ε : ℝ} (hε : 0 < ε) (θ t : ℝ) :
    (∫ ν in Ioi (0 : ℝ), Real.exp (-ε * ν) * Real.cos (θ * ν) * Real.cos (t * ν)) =
      (1 / 2 : ℝ) * (ε / ((θ - t) ^ 2 + ε ^ 2) + ε / ((θ + t) ^ 2 + ε ^ 2)) := by
  have hPoint (ν : ℝ) :
      Real.exp (-ε * ν) * Real.cos (θ * ν) * Real.cos (t * ν) =
        (1 / 2 : ℝ) * (Real.exp (-ε * ν) * Real.cos ((θ - t) * ν) +
          Real.exp (-ε * ν) * Real.cos ((θ + t) * ν)) := by
    rw [sub_mul, add_mul, ← mul_add, ← Real.two_mul_cos_mul_cos]
    ring
  simp_rw [hPoint]
  rw [integral_const_mul, integral_add (integrableOn_dampedCos hε _) (integrableOn_dampedCos hε _),
    cauchy_resolvent_laplace hε, cauchy_resolvent_laplace hε]

noncomputable def abelCircleIntegrand (u θ ε t : ℝ) : ℝ :=
  Real.exp (u * Real.cos t) *
    (ε / ((θ - t) ^ 2 + ε ^ 2) + ε / ((θ + t) ^ 2 + ε ^ 2))

/-- In the positive damped region Fubini and the elementary Laplace
cosine transform compute the full circular contribution. -/
theorem integral_schlafliCircle_with_abel_damping {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (θ : ℝ) :
    IntegrableOn (fun a : ℝ => Real.exp (-ε * a) * Real.cos (θ * a) *
      (∫ t in Icc (0 : ℝ) Real.pi, Real.exp (u * Real.cos t) * Real.cos (a * t))) (Ioi 0) ∧
    (∫ ν in Ioi (0 : ℝ), Real.exp (-ε * ν) * Real.cos (θ * ν) *
      (∫ t in Icc (0 : ℝ) Real.pi, Real.exp (u * Real.cos t) * Real.cos (ν * t))) =
      (1 / 2 : ℝ) * ∫ t in Icc (0 : ℝ) Real.pi, abelCircleIntegrand u θ ε t := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure ℝ).restrict (Icc 0 Real.pi)
  let F (a t : ℝ) := Real.exp (-ε * a) * Real.cos (θ * a) *
    (Real.exp (u * Real.cos t) * Real.cos (a * t))
  have hExp (t : ℝ) : Real.exp (u * Real.cos t) ≤ Real.exp u :=
    Real.exp_le_exp.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one t) hu.le)
  have hFreq : Integrable (fun a : ℝ => Real.exp (-ε * a)) μ :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0
  have hConst : Integrable (fun _ : ℝ => Real.exp u) ν :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hDom : Integrable (fun p : ℝ × ℝ => Real.exp (-ε * p.1) * Real.exp u) (μ.prod ν) :=
    hFreq.mul_prod hConst
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine hDom.mono' (by dsimp [Function.uncurry, F]; fun_prop) ?_
    exact ae_of_all _ fun p => by
      simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ (Real.exp (-ε * p.1) * 1) * (Real.exp u * 1) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le)
            (mul_le_mul (hExp _) (Real.abs_cos_le_one _) (abs_nonneg _) (Real.exp_pos _).le)
            (by positivity) (by positivity)
        _ = _ := by simp
  change Integrable (fun a => Real.exp (-ε * a) * Real.cos (θ * a) *
    (∫ t, Real.exp (u * Real.cos t) * Real.cos (a * t) ∂ν)) μ ∧
    (∫ a, Real.exp (-ε * a) * Real.cos (θ * a) *
    (∫ t, Real.exp (u * Real.cos t) * Real.cos (a * t) ∂ν) ∂μ) = _
  have hPoint (a : ℝ) : (∫ t, F a t ∂ν) = Real.exp (-ε * a) * Real.cos (θ * a) *
      (∫ t, Real.exp (u * Real.cos t) * Real.cos (a * t) ∂ν) := by
    simp_rw [F, integral_const_mul]
  refine ⟨hF.integral_prod_left.congr (ae_of_all _ hPoint), ?_⟩
  calc
    _ = ∫ a, ∫ t, F a t ∂ν ∂μ := by simp_rw [hPoint]
    _ = ∫ t, ∫ a, F a t ∂μ ∂ν := integral_integral_swap hF
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun t => ?_)
      have hpoint (a : ℝ) : F a t =
          Real.exp (u * Real.cos t) * (Real.exp (-ε * a) * Real.cos (θ * a) * Real.cos (t * a)) := by
        dsimp [F]
        rw [mul_comm a t]
        ring
      simp_rw [hpoint]
      rw [integral_const_mul, integral_damped_cos_product hε θ t]
      unfold abelCircleIntegrand
      ring

/-- Outside the principal angular interval both Abel regularized Poisson
kernels vanish uniformly across the circular integral. -/
theorem tendsto_integral_abelCircle_zero (u θ : ℝ) (hθ : Real.pi < |θ|) :
    Tendsto (fun n : ℕ => ∫ t in Icc (0 : ℝ) Real.pi,
      abelCircleIntegrand u θ (1 / ((n : ℝ) + 1)) t) atTop (𝓝 0) := by
  let δ := |θ| - Real.pi
  let η (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := sub_pos.mpr hθ
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hηt : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let D := 2 * Real.exp |u| / δ ^ 2
  let μ := (volume : Measure ℝ).restrict (Icc 0 Real.pi)
  have hFinite : (volume : Measure ℝ) (Icc 0 Real.pi) < ∞ := isCompact_Icc.measure_lt_top
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hFinite⟩
  have hb (n : ℕ) : ∀ᵐ t ∂μ, ‖abelCircleIntegrand u θ (η n) t‖ ≤ D * η n := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    refine ae_of_all _ fun t ht => ?_
    have htabs : |t| ≤ Real.pi := by simpa [abs_of_nonneg ht.1] using ht.2
    have hm := abs_sub_le θ t 0
    have hp := abs_sub_le θ (-t) 0
    simp only [sub_zero, sub_neg_eq_add, abs_neg] at hm hp
    have hMinus : δ ≤ |θ - t| := by dsimp [δ]; linarith only [hm, htabs]
    have hPlus : δ ≤ |θ + t| := by dsimp [δ]; linarith only [hp, htabs]
    have hDiv (s : ℝ) (hs : δ ≤ |s|) : η n / (s ^ 2 + η n ^ 2) ≤ η n / δ ^ 2 := by
      apply div_le_div_of_nonneg_left (hη n).le (sq_pos_of_pos hδ)
      rw [← sq_abs s]
      exact (pow_le_pow_left₀ hδ.le hs 2).trans (le_add_of_nonneg_right (sq_nonneg (η n)))
    have hExp : Real.exp (u * Real.cos t) ≤ Real.exp |u| := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ |u * Real.cos t| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg u)
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold abelCircleIntegrand; positivity)]
    unfold abelCircleIntegrand
    exact (mul_le_mul hExp (add_le_add (hDiv _ hMinus) (hDiv _ hPlus)) (by positivity)
      (Real.exp_pos _).le).trans_eq (by dsimp [D]; ring)
  have hμ : μ.real univ = Real.pi := by
    change ((volume : Measure ℝ).restrict (Icc 0 Real.pi)).real univ = Real.pi
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le Real.pi_nonneg, sub_zero]
  apply squeeze_zero_norm (a := fun n => Real.pi * (D * η n))
  · intro n
    have h := norm_integral_le_of_norm_le_const (μ := μ) (hb n)
    simpa only [hμ, mul_comm] using h
  · simpa using (hηt.const_mul D).const_mul Real.pi

/-- Remove positive Abel damping from an absolutely integrable frequency test. -/
theorem tendsto_integral_abel_undamped {F : ℝ → ℝ} (hF : IntegrableOn F (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ ν in Ioi (0 : ℝ),
      Real.exp (-(1 / ((n : ℝ) + 1)) * ν) * F ν) atTop (𝓝 (∫ ν in Ioi 0, F ν)) := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_integral_of_dominated_convergence (F := fun n ν => Real.exp (-a n * ν) * F ν)
    (f := F) (fun ν => ‖F ν‖) ?_ hF.norm ?_ ?_
  · intro n
    have hCont : Continuous (fun ν => Real.exp (-a n * ν)) := by fun_prop
    change AEStronglyMeasurable ((fun ν => Real.exp (-a n * ν)) * F) _
    exact hCont.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · intro n
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine ae_of_all _ fun ν hν => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha n)) (le_of_lt hν))) (norm_nonneg _)).trans_eq (one_mul _)
  · refine ae_of_all _ fun ν => ?_
    have hArg : Tendsto (fun n => -a n * ν) atTop (𝓝 0) := by
      simpa only [neg_zero, zero_mul] using ht.neg.mul_const ν
    have hExp : Tendsto (fun n => Real.exp (-a n * ν)) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hArg
      change Tendsto (fun n => Real.exp (-a n * ν)) atTop (𝓝 (Real.exp 0)) at h
      simpa only [Real.exp_zero] using h
    simpa only [one_mul] using hExp.mul_const (F ν)

end BrownianWinding

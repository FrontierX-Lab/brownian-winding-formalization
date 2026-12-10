import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped Topology

/-- The real ray appearing in the Schläfli integral for positive order. -/
noncomputable def schlafliRay (ν u : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t - ν * t)

noncomputable def scaledRayIntegrand (ν a s : ℝ) : ℝ :=
  (1 - Real.exp (-(s + a ^ 2 / s))) * s ^ (-ν - 1)

private theorem one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x ∧ 1 - Real.exp (-x) ≤ 1 := by
  have h₀ : Real.exp (-x) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hx)
  exact ⟨sub_nonneg.mpr h₀, by linarith [Real.one_sub_le_exp_neg x],
    sub_le_self _ (Real.exp_pos _).le⟩

/-- At radius zero the positive-order ray becomes an elementary exponential integral. -/
theorem schlafliRay_zero {ν : ℝ} (hν : 0 < ν) : schlafliRay ν 0 = 1 / ν := by
  unfold schlafliRay
  simp only [neg_zero, zero_mul, zero_sub, ← neg_mul]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hν) 0]
  simp

private theorem schlafliRay_integrable {ν u : ℝ} (hν : 0 < ν) (hu : 0 ≤ u) :
    IntegrableOn (fun t : ℝ => Real.exp (-u * Real.cosh t - ν * t)) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).mono'
  · exact (show Continuous (fun t : ℝ => Real.exp (-u * Real.cosh t - ν * t)) by fun_prop).aestronglyMeasurable
  · exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      linarith only [mul_nonneg hu (Real.cosh_pos t).le]

/-- `s = a * exp t` isolates the fractional power in the small-radius ray. -/
theorem schlafliRay_scaled_substitution {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    (1 / ν - schlafliRay ν (2 * a)) / a ^ ν = ∫ s in Ioi a, scaledRayIntegrand ν a s := by
  let S (t : ℝ) := a * Real.exp t
  have hS t : 0 < S t := mul_pos ha (Real.exp_pos t)
  have hImage : S '' Ioi (0 : ℝ) = Ioi a := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      change a < a * Real.exp t
      have he : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
      simpa only [mul_one] using mul_lt_mul_of_pos_left he ha
    · intro hs
      have hs' : 1 < s / a := (one_lt_div ha).2 hs
      refine ⟨Real.log (s / a), Real.log_pos hs', ?_⟩
      dsimp [S]
      rw [Real.exp_log (zero_lt_one.trans hs')]
      field_simp
  have hInjective : InjOn S (Ioi (0 : ℝ)) := by
    intro t _ v _ hv
    exact Real.exp_injective (mul_left_cancel₀ ha.ne' hv)
  have hDeriv t (ht : t ∈ Ioi (0 : ℝ)) : HasDerivWithinAt S (S t) (Ioi (0 : ℝ)) t :=
    ((Real.hasDerivAt_exp t).const_mul a).hasDerivWithinAt
  have hSub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInjective
    (scaledRayIntegrand ν a)
  rw [hImage] at hSub
  have hLocal t : |S t| • scaledRayIntegrand ν a (S t) =
      (a ^ ν)⁻¹ * (Real.exp (-ν * t) - Real.exp (-(2 * a) * Real.cosh t - ν * t)) := by
    have hCosh : S t + a ^ 2 / S t = (2 * a) * Real.cosh t := by
      rw [Real.cosh_eq, Real.exp_neg]
      dsimp [S]
      field_simp [(Real.exp_pos t).ne', ha.ne']
    have hPow : S t * (S t) ^ (-ν - 1) = (a ^ ν)⁻¹ * Real.exp (-ν * t) := by
      rw [show -ν - 1 = -1 + -ν by ring, Real.rpow_add (hS t), Real.rpow_neg_one,
        ← mul_assoc, mul_inv_cancel₀ (hS t).ne', one_mul]
      unfold S
      rw [Real.mul_rpow ha.le (Real.exp_pos t).le, Real.rpow_neg ha.le, ← Real.exp_mul,
        mul_comm t (-ν)]
    rw [abs_of_pos (hS t), smul_eq_mul, scaledRayIntegrand, hCosh]
    rw [show -(2 * a) * Real.cosh t - ν * t = -((2 * a) * Real.cosh t) + -ν * t by ring,
      Real.exp_add]
    calc
      _ = (S t * (S t) ^ (-ν - 1)) * (1 - Real.exp (-((2 * a) * Real.cosh t))) := by ring
      _ = _ := by rw [hPow]; ring
  rw [hSub]
  simp_rw [hLocal, integral_const_mul]
  rw [integral_sub (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0)
    (schlafliRay_integrable hν (by positivity : 0 ≤ 2 * a))]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hν) 0]
  simp [schlafliRay, div_eq_mul_inv, mul_comm]

private noncomputable def scaledRayMajorant (ν : ℝ) (s : ℝ) : ℝ :=
  (Ioo (0 : ℝ) 2).indicator (fun z => 2 * z ^ (-ν)) s +
    (Ioi (1 : ℝ)).indicator (fun z => z ^ (-ν - 1)) s

private theorem scaledRayMajorant_integrable {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    IntegrableOn (scaledRayMajorant ν) (Ioi 0) := by
  have hNear : IntegrableOn (fun s : ℝ => 2 * s ^ (-ν)) (Ioo 0 2) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 2)).2
      (by linarith : -1 < -ν)).const_mul 2
  have hFar : IntegrableOn (fun s : ℝ => s ^ (-ν - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hSum := ((integrable_indicator_iff measurableSet_Ioo).2 hNear).add
    ((integrable_indicator_iff measurableSet_Ioi).2 hFar)
  exact hSum.integrableOn

private theorem scaledRayMajorant_nonneg {ν s : ℝ} (hs : 0 < s) : 0 ≤ scaledRayMajorant ν s := by
  simp only [scaledRayMajorant, Set.indicator]
  apply add_nonneg <;> split_ifs <;> positivity

private theorem norm_scaledRayIntegrand_le {ν a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (has : a < s) :
    ‖scaledRayIntegrand ν a s‖ ≤ scaledRayMajorant ν s := by
  have hX : 0 ≤ s + a ^ 2 / s := by positivity
  have hS : s + a ^ 2 / s ≤ 2 * s := by
    have hSq : a ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ha has.le 2
    have hDiv : a ^ 2 / s ≤ s := (div_le_iff₀ hs).2 (by nlinarith only [hSq])
    linarith
  obtain ⟨hp, hlin, hOne⟩ := one_sub_exp_neg_bounds hX
  have hP : 0 ≤ s ^ (-ν - 1) := Real.rpow_nonneg hs.le _
  have hMain := mul_nonneg hp hP
  rw [Real.norm_eq_abs, scaledRayIntegrand, abs_of_nonneg hMain]
  by_cases htwo : s < 2
  · have hMem : s ∈ Ioo (0 : ℝ) 2 := ⟨hs, htwo⟩
    have hRight : 0 ≤ (Ioi (1 : ℝ)).indicator (fun z => z ^ (-ν - 1)) s := by
      simp only [Set.indicator]
      split_ifs <;> positivity
    calc
      _ ≤ (2 * s) * s ^ (-ν - 1) := mul_le_mul_of_nonneg_right (hlin.trans hS) hP
      _ = 2 * s ^ (-ν) := by
        calc
          _ = 2 * (s ^ (1 : ℝ) * s ^ (-ν - 1)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hs, show (1 : ℝ) + (-ν - 1) = -ν by ring]
      _ ≤ _ := by rw [scaledRayMajorant, indicator_of_mem hMem]; linarith
  · have hMem : s ∈ Ioi (1 : ℝ) := by change 1 < s; linarith
    have hLeft : 0 ≤ (Ioo (0 : ℝ) 2).indicator (fun z => 2 * z ^ (-ν)) s := by
      simp only [Set.indicator]
      split_ifs <;> positivity
    calc
      _ ≤ 1 * s ^ (-ν - 1) := mul_le_mul_of_nonneg_right hOne hP
      _ ≤ _ := by rw [one_mul, scaledRayMajorant, indicator_of_mem hMem]; linarith

private theorem measurable_scaledRayIntegrand (ν a : ℝ) : Measurable (scaledRayIntegrand ν a) := by
  unfold scaledRayIntegrand
  fun_prop

/-- The transformed ray converges in integral on the positive half-line. -/
theorem tendsto_scaledRay_integral {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    Tendsto (fun a : ℝ => ∫ s in Ioi a, scaledRayIntegrand ν a s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-ν - 1))) := by
  let F (a : ℝ) : ℝ → ℝ := (Ioi a).indicator (scaledRayIntegrand ν a)
  have hEq : (fun a : ℝ => ∫ s in Ioi a, scaledRayIntegrand ν a s) =ᶠ[𝓝[>] 0]
      (fun a : ℝ => ∫ s in Ioi (0 : ℝ), F a s) := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp only [F, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    rw [inter_eq_left.mpr (Ioi_subset_Ioi ha.le)]
  apply Tendsto.congr' hEq.symm
  apply tendsto_integral_filter_of_dominated_convergence (scaledRayMajorant ν)
  · exact Eventually.of_forall fun a => ((measurable_scaledRayIntegrand ν a).indicator measurableSet_Ioi).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s (hs : 0 < s)
    by_cases has : s ∈ Ioi a
    · simpa only [F, indicator_of_mem has] using norm_scaledRayIntegrand_le ha.le hs has
    · simp only [F, indicator_of_notMem has, norm_zero]
      exact scaledRayMajorant_nonneg hs
  · exact scaledRayMajorant_integrable hν hν'
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s (hs : 0 < s)
    have hCont : ContinuousAt (fun a : ℝ => scaledRayIntegrand ν a s) 0 := by unfold scaledRayIntegrand; fun_prop
    have hLim : Tendsto (fun a : ℝ => scaledRayIntegrand ν a s) (𝓝[>] 0)
        (𝓝 ((1 - Real.exp (-s)) * s ^ (-ν - 1))) := by
      simpa only [scaledRayIntegrand, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, add_zero] using
        hCont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    apply hLim.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with a (ha : a < s)
    exact (indicator_of_mem (show s ∈ Ioi a from ha) _).symm

private theorem integrableOn_scaledRay_limit {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    IntegrableOn (fun s : ℝ => (1 - Real.exp (-s)) * s ^ (-ν - 1)) (Ioi 0) := by
  apply (scaledRayMajorant_integrable hν hν').mono'
  · fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s (hs : 0 < s)
    simpa [scaledRayIntegrand] using norm_scaledRayIntegrand_le le_rfl hs hs

/-- The normalized limiting integral equals the positive Gamma integral
after one integration by parts with both boundary terms zero. -/
theorem integral_ray_limit_eq_gamma {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    (∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-ν - 1)) = Real.Gamma (1 - ν) / ν := by
  let U (s : ℝ) := 1 - Real.exp (-s)
  let V (s : ℝ) := s ^ (-ν)
  have hU s (_ : s ∈ Ioi (0 : ℝ)) : HasDerivAt U (Real.exp (-s)) s := by
    simpa [U] using (((hasDerivAt_id s).neg.exp).const_sub (1 : ℝ))
  have hV s (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt V ((-ν) * s ^ (-ν - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs))
  have hGamma := Real.GammaIntegral_convergent (sub_pos.mpr hν')
  rw [show 1 - ν - 1 = -ν by ring] at hGamma
  have hI : IntegrableOn (U * fun s : ℝ => (-ν) * s ^ (-ν - 1)) (Ioi 0) := by
    have hi : IntegrableOn (fun s : ℝ => (-ν) * ((1 - Real.exp (-s)) * s ^ (-ν - 1))) (Ioi 0) :=
      (integrableOn_scaledRay_limit hν hν').const_mul (-ν)
    exact hi.congr_fun (fun s _ => by simp only [Pi.mul_apply, U]; ring) measurableSet_Ioi
  have hNear : Tendsto (U * V) (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun s : ℝ => s ^ (1 - ν)) (𝓝[>] 0) (𝓝 0) := by
      have hC : ContinuousAt (fun s : ℝ => s ^ (1 - ν)) 0 :=
        (Real.continuous_rpow_const (sub_nonneg.mpr hν'.le)).continuousAt
      simpa only [Real.zero_rpow (sub_pos.mpr hν').ne'] using
        hC.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    apply squeeze_zero' _ _ hp
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact mul_nonneg (one_sub_exp_neg_bounds hs.le).1 (Real.rpow_nonneg hs.le _)
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      change U s * V s ≤ s ^ (1 - ν)
      rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (one_sub_exp_neg_bounds hs.le).2.1 (Real.rpow_nonneg hs.le _)
  have hFar : Tendsto (U * V) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_rpow_neg_atTop hν)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact mul_nonneg (one_sub_exp_neg_bounds hs.le).1 (Real.rpow_nonneg hs.le _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      change U s * V s ≤ V s
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_sub_exp_neg_bounds hs.le).2.2
        (Real.rpow_nonneg hs.le (-ν))
  have hParts := integral_Ioi_mul_deriv_eq_deriv_mul hU hV hI
    (show IntegrableOn ((fun s : ℝ => Real.exp (-s)) * V) (Ioi 0) from hGamma) hNear hFar
  have hFactor : (∫ s in Ioi (0 : ℝ), U s * ((-ν) * s ^ (-ν - 1))) =
      (-ν) * ∫ s in Ioi (0 : ℝ), U s * s ^ (-ν - 1) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by ring
  rw [hFactor, sub_self, zero_sub] at hParts
  have hG : (∫ s in Ioi (0 : ℝ), Real.exp (-s) * V s) = Real.Gamma (1 - ν) := by
    rw [Real.Gamma_eq_integral (sub_pos.mpr hν'), show 1 - ν - 1 = -ν by ring]
  rw [hG] at hParts
  exact (eq_div_iff hν.ne').2 (by change _ * ν = _; linarith only [hParts])

/-- Exact first fractional term of the positive-order Schläfli ray at zero. -/
theorem tendsto_schlafliRay_deficit {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    Tendsto (fun a : ℝ => (1 / ν - schlafliRay ν (2 * a)) / a ^ ν) (𝓝[>] 0)
      (𝓝 (Real.Gamma (1 - ν) / ν)) := by
  rw [← integral_ray_limit_eq_gamma hν hν']
  apply (tendsto_scaledRay_integral hν hν').congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  exact (schlafliRay_scaled_substitution hν ha).symm

#print axioms schlafliRay_scaled_substitution
#print axioms integral_ray_limit_eq_gamma
#print axioms tendsto_schlafliRay_deficit

end BrownianWinding

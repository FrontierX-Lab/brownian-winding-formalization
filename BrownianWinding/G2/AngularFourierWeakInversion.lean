import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Prod

namespace BrownianWinding

open MeasureTheory Complex Filter Set
open scoped ContDiff FourierTransform SchwartzMap InnerProductSpace Topology

noncomputable def angularPhase (a x ξ : ℝ) : ℂ :=
  Complex.exp (((a * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)

private theorem norm_angularPhase (a x ξ : ℝ) : ‖angularPhase a x ξ‖ = 1 := by
  simp [angularPhase, Complex.norm_exp, Complex.mul_re]

private theorem continuous_angularPhase (a : ℝ) :
    Continuous (fun p : ℝ × ℝ => angularPhase a p.1 p.2) := by
  unfold angularPhase
  fun_prop

private theorem integrable_angularPhase_prod {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {U V : ℝ → ℂ} (hU : Integrable U μ) (hV : Integrable V ν) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => angularPhase a p.1 p.2 * U p.1 * V p.2) (μ.prod ν) := by
  refine (hU.norm.mul_prod hV.norm).mono' ?_ ?_
  · exact ((continuous_angularPhase a).aestronglyMeasurable.mul
      hU.aestronglyMeasurable.comp_fst).mul hV.aestronglyMeasurable.comp_snd
  · exact ae_of_all _ fun p => by simp [norm_mul, norm_angularPhase]

private theorem angularPhase_charFun (μ : Measure ℝ) (ξ : ℝ) :
    (∫ x, angularPhase (2 * Real.pi) x ξ ∂μ) = charFun μ (2 * Real.pi * ξ) := by
  simp only [angularPhase, charFun_apply, ← smul_eq_mul (2 * Real.pi) ξ, real_inner_smul_right]

/-- The inverse characteristic-function integral with Mathlib's Fourier normalization. -/
noncomputable def angularInversion (P : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ξ : ℝ, angularPhase (-2 * Real.pi) x ξ * P ξ

/-- Fourier inversion tested against a Schwartz function, for any finite positive
measure whose scaled characteristic function is integrable. -/
theorem integral_schwartz_eq_angularInversion (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hφ : Integrable (fun ξ : ℝ => charFun μ (2 * Real.pi * ξ))) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, g x ∂μ) = ∫ x, g x * angularInversion (fun ξ => charFun μ (2 * Real.pi * ξ)) x := by
  let P (ξ : ℝ) := charFun μ (2 * Real.pi * ξ)
  let H : 𝓢(ℝ, ℂ) := 𝓕 g
  have h_inv (x : ℝ) : g x = ∫ ξ, angularPhase (2 * Real.pi) x ξ * H ξ := by
    have hInv : 𝓕⁻ H = g := FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) g
    have h := congrArg (fun q : 𝓢(ℝ, ℂ) => q x) hInv
    rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp only [angularPhase, smul_eq_mul, real_inner_comm]
  have h_fourier (ξ : ℝ) : H ξ = ∫ x, angularPhase (-2 * Real.pi) x ξ * g x := by
    change (𝓕 g) ξ = _
    rw [SchwartzMap.fourier_coe, Real.fourier_eq'] <;>
      simp only [angularPhase, smul_eq_mul]
  have hU : Integrable (fun _ : ℝ => (1 : ℂ)) μ := integrable_const _
  have hA := integrable_angularPhase_prod hU (H.integrable (μ := (volume : Measure ℝ))) (2 * Real.pi)
  have hB := integrable_angularPhase_prod (g.integrable (μ := (volume : Measure ℝ))) hφ (-2 * Real.pi)
  calc
    _ = ∫ x, (∫ ξ, angularPhase (2 * Real.pi) x ξ * 1 * H ξ) ∂μ := by
      exact integral_congr_ae (ae_of_all _ fun x => by simpa only [mul_one] using h_inv x)
    _ = ∫ ξ, (∫ x, angularPhase (2 * Real.pi) x ξ * 1 * H ξ ∂μ) :=
      integral_integral_swap hA
    _ = ∫ ξ, H ξ * P ξ := by
      apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
      change (∫ x, angularPhase (2 * Real.pi) x ξ * 1 * H ξ ∂μ) = H ξ * P ξ
      simp only [mul_one]
      rw [integral_mul_const, angularPhase_charFun]
      exact mul_comm _ _
    _ = ∫ ξ, ∫ x, angularPhase (-2 * Real.pi) x ξ * g x * P ξ := by
      apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
      rw [h_fourier, integral_mul_const]
    _ = ∫ x, ∫ ξ, angularPhase (-2 * Real.pi) x ξ * g x * P ξ :=
      (integral_integral_swap hB).symm
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [angularInversion, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp [P]; ring)

theorem continuous_angularInversion {P : ℝ → ℂ} (hP : Integrable P) :
    Continuous (angularInversion P) := by
  apply continuous_of_dominated (bound := fun ξ => ‖P ξ‖)
  · intro x
    exact ((continuous_angularPhase _).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      hP.aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun ξ => by simp [norm_mul, norm_angularPhase]
  · exact hP.norm
  · refine ae_of_all _ fun ξ => ?_
    exact ((continuous_angularPhase _).comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem integral_smooth_eq_re_angularInversion (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hφ : Integrable (fun ξ : ℝ => charFun μ (2 * Real.pi * ξ)))
    {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, f x ∂μ) = ∫ x, f x * (angularInversion (fun ξ => charFun μ (2 * Real.pi * ξ)) x).re := by
  let K := angularInversion (fun ξ => charFun μ (2 * Real.pi * ξ))
  have hcompact : HasCompactSupport (fun x => (f x : ℂ)) := hc.comp_left Complex.ofReal_zero
  let g : 𝓢(ℝ, ℂ) := hcompact.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs)
  have hg (x : ℝ) : g x = (f x : ℂ) := rfl
  have hK := continuous_angularInversion hφ
  have hSupp : HasCompactSupport (fun x => g x * K x) := by
    refine HasCompactSupport.of_support_subset_isCompact hc ?_
    intro x hx
    apply subset_closure
    intro hZero
    have hxZero : g x * K x = 0 := by simp only [hg, hZero, Complex.ofReal_zero, zero_mul]
    exact (Function.mem_support.1 hx) hxZero
  have hgK : Integrable (fun x => g x * K x) :=
    (g.continuous.mul hK).integrable_of_hasCompactSupport hSupp
  have h := congrArg Complex.re (integral_schwartz_eq_angularInversion μ hφ g)
  change (∫ x, g x ∂μ).re = (∫ x, g x * K x).re at h
  have hRe : (∫ x, g x * K x).re = ∫ x, (g x * K x).re :=
    (Complex.reCLM.integral_comp_comm hgK).symm
  rw [hRe] at h
  simp_rw [hg] at h
  rw [integral_complex_ofReal, Complex.ofReal_re] at h
  simpa only [K, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

/-- Test with a nonnegative smooth bump where a negative density would persist. -/
theorem angularInversion_real_nonnegative (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hφ : Integrable (fun ξ : ℝ => charFun μ (2 * Real.pi * ξ))) (x : ℝ) :
    0 ≤ (angularInversion (fun ξ => charFun μ (2 * Real.pi * ξ)) x).re := by
  let K (y : ℝ) := (angularInversion (fun ξ => charFun μ (2 * Real.pi * ξ)) y).re
  have hK : Continuous K := Complex.continuous_re.comp (continuous_angularInversion hφ)
  by_contra! hneg
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hK continuous_const) x hneg
  let b : ContDiffBump x := ⟨ε / 2, ε, by positivity, by linarith⟩
  let F (y : ℝ) := -(b y * K y)
  have hF : Continuous F := (b.continuous.mul hK).neg
  have hFi : Integrable F := hF.integrable_of_hasCompactSupport b.hasCompactSupport.mul_right.neg
  have hF₀ : 0 ≤ F := by
    intro y
    by_cases h : y ∈ Metric.ball x ε
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos b.nonneg (hball h).le)
    · simp [F, b.zero_of_le_dist (le_of_not_gt h)]
  have hb : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hFx : F x ≠ 0 := by
    have hKx : K x ≠ 0 := hneg.ne
    simpa only [F, hb, one_mul, neg_ne_zero] using hKx
  have hpos := integral_pos_of_integrable_nonneg_nonzero hF hFi hF₀ hFx
  have htest := integral_smooth_eq_re_angularInversion μ hφ b.contDiff b.hasCompactSupport
  have hnonneg : 0 ≤ ∫ y, b y ∂μ := integral_nonneg b.nonneg'
  have hNegIntegral : (∫ y, F y) = -(∫ y, b y * K y) := integral_neg _
  change (∫ y, b y ∂μ) = ∫ y, b y * K y at htest
  rw [hNegIntegral, ← htest] at hpos
  exact (not_lt_of_ge hnonneg) (neg_pos.mp hpos)

private theorem measure_eq_of_smooth_compact_integrals {μ ν : Measure ℝ}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
        (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  classical
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let K := tsupport (fun x => f x)
  have hK : IsCompact K := f.hasCompactSupport
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₁ (n : ℕ) : δ n ≤ 1 :=
    (div_le_one (by positivity)).2 (by simp)
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hExists (n : ℕ) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, dist (g x) (f x) < δ n) ∧ Function.support g ⊆ Function.support f :=
    f.continuous.exists_contDiff_approx (⊤ : ℕ∞) continuous_const (fun _ => hδ n)
  choose g hgSmooth hgClose hgSupp using hExists
  have hgK (n : ℕ) : HasCompactSupport (g n) :=
    HasCompactSupport.of_support_subset_isCompact hK ((hgSupp n).trans subset_closure)
  have hPoint (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδt ε hε
    refine ⟨N, fun n hn => (hgClose n x).trans ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (hδ n).le] using hN n hn
  have hgLimit (ρ : Measure ℝ) [IsLocallyFiniteMeasure ρ] :
      Tendsto (fun n => ∫ x, g n x ∂ρ) atTop (𝓝 (∫ x, f x ∂ρ)) := by
    let bound (x : ℝ) := ‖f x‖ + K.indicator (fun _ => (1 : ℝ)) x
    have hi : Integrable bound ρ :=
      f.integrable.norm.add ((integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet)
    apply tendsto_integral_of_dominated_convergence bound
      (fun n => (hgSmooth n).continuous.aestronglyMeasurable) hi
    · intro n
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ K
      · rw [show bound x = ‖f x‖ + 1 by simp [bound, hx]]
        have hd : ‖g n x - f x‖ < δ n := by simpa [dist_eq_norm] using hgClose n x
        calc
          _ = ‖(g n x - f x) + f x‖ := by rw [sub_add_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (by linarith [hδ₁ n])
      · have hz : g n x = 0 := by
          apply Function.notMem_support.mp
          exact fun hh => hx (subset_closure (hgSupp n hh))
        simp [bound, hx, hz]
    · exact ae_of_all _ hPoint
  have hm := hgLimit μ
  have hn := hgLimit ν
  have heq : (fun n => ∫ x, g n x ∂μ) = fun n => ∫ x, g n x ∂ν :=
    funext fun n => h (hgSmooth n) (hgK n)
  rw [heq] at hm
  exact tendsto_nhds_unique hm hn

/-- A finite measure with integrable scaled characteristic function is given
by the continuous real inverse Fourier density. -/
theorem measure_eq_withDensity_angularInversion (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hφ : Integrable (fun ξ : ℝ => charFun μ (2 * Real.pi * ξ))) :
    μ = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal
      (angularInversion (fun ξ => charFun μ (2 * Real.pi * ξ)) x).re) := by
  let K (x : ℝ) := (angularInversion (fun ξ => charFun μ (2 * Real.pi * ξ)) x).re
  have hK : Continuous K := Complex.continuous_re.comp (continuous_angularInversion hφ)
  letI : IsLocallyFiniteMeasure ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (K x)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hK
  apply measure_eq_of_smooth_compact_integrals
  intro f hf hfc
  rw [integral_withDensity_eq_integral_toReal_smul hK.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hEq (x : ℝ) : (ENNReal.ofReal (K x)).toReal • f x = f x * K x := by
    rw [ENNReal.toReal_ofReal (angularInversion_real_nonnegative μ hφ x), smul_eq_mul, mul_comm]
  simp_rw [hEq]
  exact integral_smooth_eq_re_angularInversion μ hφ hf hfc

#print axioms integral_schwartz_eq_angularInversion
#print axioms angularInversion_real_nonnegative
#print axioms measure_eq_withDensity_angularInversion

end BrownianWinding

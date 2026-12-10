import BrownianWinding.G2.AngularFourierWeakInversion
import BrownianWinding.G2.LiftedDensityAnalytic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-- Monotonicity of the positive Bessel series in its argument at fixed nonnegative order. -/
theorem besselIFirst_mono_arg {ν u v : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) (huv : u ≤ v) :
    besselIFirst ν u ≤ besselIFirst ν v := by
  have hv := hu.trans_le huv
  unfold besselIFirst
  refine (summable_besselIFirst_terms hν hu).tsum_le_tsum (fun j => ?_)
    (summable_besselIFirst_terms hν hv)
  apply div_le_div_of_nonneg_right
  · exact Real.rpow_le_rpow (div_nonneg hu.le (by norm_num))
      (div_le_div_of_nonneg_right huv (by norm_num)) (by positivity)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le

/-- The radial prefactor for a physical duration and positive radii. -/
noncomputable def liftedRadialPrefactor (h r s : ℝ) : ℝ :=
  (s / h) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * h))

/-- The radial kernel at a signed frequency. The guard gives a measurable extension. -/
noncomputable def liftedRadialOrderKernel (h r s ν : ℝ) : ℝ :=
  if 0 < r * s / h then liftedRadialPrefactor h r s * besselIFirst |ν| (r * s / h) else 0

theorem measurable_liftedRadialOrderKernel (h r : ℝ) :
    Measurable (fun p : ℝ × ℝ => liftedRadialOrderKernel h r p.1 p.2) := by
  have hWeight : Measurable (fun p : ℝ × ℝ => liftedRadialPrefactor h r p.1) := by
    unfold liftedRadialPrefactor
    fun_prop
  have hInput : Measurable (fun p : ℝ × ℝ => (|p.2|, r * p.1 / h)) := by fun_prop
  have hB := measurable_besselIFirst_nonnegativeOrder_positiveArgument.comp hInput
  convert hWeight.mul hB using 1
  funext p
  simp only [Pi.mul_apply, Function.comp_apply, abs_nonneg, true_and, mul_ite, mul_zero,
    liftedRadialOrderKernel]

/-- The even extension of the integrable order profile to the full frequency axis. -/
theorem integrable_besselIFirst_abs_order {u : ℝ} (hu : 0 < u) :
    Integrable (fun ν : ℝ => besselIFirst |ν| u) := by
  have hPos : IntegrableOn (fun ν : ℝ => besselIFirst |ν| u) (Ici 0) :=
    (integrableOn_congr_fun (fun ν hν => by rw [abs_of_nonneg (mem_Ici.mp hν)])
      measurableSet_Ici).2 (integrableOn_besselIFirst_order hu)
  have hNeg : IntegrableOn (fun ν : ℝ => besselIFirst |ν| u) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    have hReflect : ((fun ν : ℝ => besselIFirst |ν| u) ∘ fun x => -x) =
        fun ν => besselIFirst |ν| u := by
      funext ν
      simp only [Function.comp_apply, abs_neg]
    rw [hReflect, neg_preimage, neg_Iic, neg_zero]
    exact hPos
  have hOpen : IntegrableOn (fun ν : ℝ => besselIFirst |ν| u) (Ioi 0) :=
    hPos.mono_set Ioi_subset_Ici_self
  have hUnion := hNeg.union hOpen
  rwa [Iic_union_Ioi, integrableOn_univ] at hUnion

private theorem liftedRadialPrefactor_bounds {h r s b : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hsb : s ≤ b) :
    0 ≤ liftedRadialPrefactor h r s ∧ liftedRadialPrefactor h r s ≤ b / h := by
  have hExp : Real.exp (-(r ^ 2 + s ^ 2) / (2 * h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (add_nonneg (sq_nonneg r) (sq_nonneg s))) (by positivity))
  exact ⟨mul_nonneg (div_nonneg hs.le hh.le) (Real.exp_pos _).le,
    (mul_le_of_le_one_right (div_nonneg hs.le hh.le) hExp).trans
      (div_le_div_of_nonneg_right hsb hh.le)⟩

theorem liftedRadialOrderKernel_bound {h r s b ν : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hs : 0 < s) (hsb : s ≤ b) :
    ‖liftedRadialOrderKernel h r s ν‖ ≤ b / h * besselIFirst |ν| (r * b / h) := by
  have hu : 0 < r * s / h := div_pos (mul_pos hr hs) hh
  have huv : r * s / h ≤ r * b / h :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsb hr.le) hh.le
  have hI := besselIFirst_nonnegative (abs_nonneg ν) hu.le
  have hWeight := liftedRadialPrefactor_bounds (r := r) hh hs hsb
  rw [Real.norm_eq_abs, liftedRadialOrderKernel, if_pos hu,
    abs_of_nonneg (mul_nonneg hWeight.1 hI)]
  exact mul_le_mul hWeight.2 (besselIFirst_mono_arg (abs_nonneg ν) hu huv) hI
    (div_nonneg (hs.le.trans hsb) hh.le)

/-- Absolute integrability on every bounded positive radial slice, even without a lower cutoff. -/
theorem integrable_liftedRadialOrderKernel_prod {h r b : ℝ} (hh : 0 < h) (hr : 0 < r) (hb : 0 < b)
    {S : Set ℝ} (hS : MeasurableSet S) (hSb : S ⊆ Ioc 0 b) :
    Integrable (fun p : ℝ × ℝ => liftedRadialOrderKernel h r p.1 p.2)
      (((volume : Measure ℝ).restrict S).prod volume) := by
  have hFinite : (volume : Measure ℝ) S ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := (0 : ℝ)) (b := b)).measure_ne_top
      (measure_mono (hSb.trans Ioc_subset_Icc_self))
  have hConst : Integrable (fun _ : ℝ => b / h) ((volume : Measure ℝ).restrict S) :=
    integrableOn_const hFinite
  have hFreq := integrable_besselIFirst_abs_order (div_pos (mul_pos hr hb) hh)
  refine (hConst.mul_prod hFreq).mono'
    (measurable_liftedRadialOrderKernel h r).aestronglyMeasurable ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂(((volume : Measure ℝ).restrict S).prod volume), p.1 ∈ S :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).restrict S)
      (ν := (volume : Measure ℝ))).ae (ae_restrict_mem hS)
  exact hae.mono fun p hp => liftedRadialOrderKernel_bound hh hr (hSb hp).1 (hSb hp).2

/-- The real slice coefficient at an unscaled characteristic-function frequency. -/
noncomputable def liftedRadialSliceCoefficient (h r : ℝ) (S : Set ℝ) (ν : ℝ) : ℝ :=
  ∫ s in S, liftedRadialOrderKernel h r s ν

theorem liftedRadialSliceCoefficient_even (h r : ℝ) (S : Set ℝ) :
    Function.Even (liftedRadialSliceCoefficient h r S) := by
  intro ν
  simp only [liftedRadialSliceCoefficient, liftedRadialOrderKernel, abs_neg]

/-- The real inverse density of a single positive radial value in ordinary area coordinates. -/
theorem liftedEndpointDensity_weight_eq_order_integral {h r s : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hs : 0 < s) (θ : ℝ) :
    s * liftedEndpointDensity h r s θ =
      (1 / Real.pi) * ∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * liftedRadialOrderKernel h r s ν := by
  have hu : 0 < r * s / h := div_pos (mul_pos hr hs) hh
  have he :
      (∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * liftedRadialOrderKernel h r s ν) =
      liftedRadialPrefactor h r s *
        (∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * besselIFirst ν (r * s / h)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro ν hν
    simp only [liftedRadialOrderKernel, if_pos hu, abs_of_nonneg (mem_Ioi.mp hν).le]
    ring
  rw [he, liftedEndpointDensity, liftedRadialPrefactor]
  field_simp [hh.ne', Real.pi_ne_zero] <;> ring
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ν _
  change Real.cos (ν * θ) * besselIFirst ν (s * r * h⁻¹) =
    Real.cos (θ * ν) * besselIFirst ν (s * r * h⁻¹)
  rw [mul_comm ν θ]

/-- Rescale the frequency by 2π and pair the two halves of a real even coefficient. -/
theorem angularInversion_re_of_even_real {P : ℝ → ℝ} (hP : Integrable P)
    (hEven : Function.Even P) (θ : ℝ) :
    (angularInversion (fun ω => (P (2 * Real.pi * ω) : ℂ)) θ).re =
      (1 / Real.pi) * ∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * P ν := by
  let F (ν : ℝ) : ℂ := Complex.exp ((-(ν * θ) : ℝ) * Complex.I) * (P ν : ℂ)
  let G (ν : ℝ) : ℝ := Real.cos (ν * θ) * P ν
  have hPhase : Continuous (fun ν : ℝ => Complex.exp ((-(ν * θ) : ℝ) * Complex.I)) := by fun_prop
  have hPC : Integrable (fun ν => (P ν : ℂ)) := hP.ofReal
  have hF : Integrable F := by
    refine hP.norm.mono' (hPhase.aestronglyMeasurable.mul hPC.aestronglyMeasurable) ?_
    exact ae_of_all _ fun ν => by
      simp only [F, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, le_rfl]
  have hChange :
      angularInversion (fun ω => (P (2 * Real.pi * ω) : ℂ)) θ = ∫ ω, F (2 * Real.pi * ω) := by
    unfold angularInversion
    apply integral_congr_ae (ae_of_all _ fun ω => ?_)
    change Complex.exp ((((-2 * Real.pi) * ⟪θ, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      (P (2 * Real.pi * ω) : ℂ) = F (2 * Real.pi * ω)
    rw [Real.inner_apply, show (-2 * Real.pi) * (θ * ω) = -((2 * Real.pi * ω) * θ) by ring] <;> rfl
  have hRe (ν : ℝ) : (F ν).re = G ν := by
    simp only [F, G, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hAbs : (fun ν => G |ν|) = G := by
    funext ν
    rcases le_total 0 ν with hν | hν
    · rw [abs_of_nonneg hν]
    · rw [abs_of_nonpos hν]
      dsimp [G]
      rw [neg_mul, Real.cos_neg, hEven ν]
  have hHalf : (∫ ν, G ν) = 2 * ∫ ν in Ioi (0 : ℝ), G ν := by
    calc
      _ = ∫ ν, G |ν| := by rw [hAbs]
      _ = _ := integral_comp_abs
  have hTwo : 0 < 2 * Real.pi := by positivity
  have hIntRe : (∫ ν, F ν).re = ∫ ν, (F ν).re :=
    (Complex.reCLM.integral_comp_comm hF).symm
  rw [hChange, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hTwo),
    Complex.smul_re, hIntRe]
  change (2 * Real.pi)⁻¹ * (∫ ν, (F ν).re) = _
  simp_rw [hRe]
  rw [hHalf]
  change (2 * Real.pi)⁻¹ * (2 * ∫ ν in Ioi (0 : ℝ), G ν) =
    (1 / Real.pi) * (∫ ν in Ioi (0 : ℝ), G ν)
  field_simp [Real.pi_ne_zero] <;> ring

/-- Exact inverse density for an angular law whose characteristic function is the radial-slice integral. -/
theorem angularInversion_eq_real_radialSlice {h r b : ℝ} (hh : 0 < h) (hr : 0 < r) (hb : 0 < b)
    (A : Measure ℝ) {S : Set ℝ} (hS : MeasurableSet S) (hSb : S ⊆ Ioc 0 b)
    (hChar : ∀ ν : ℝ, charFun A ν =
      ((∫ s in S, s / h * Real.exp (-(r ^ 2 + s ^ 2) / (2 * h)) *
        besselIFirst |ν| (r * s / h)) : ℂ)) :
    Integrable (fun ω : ℝ => charFun A (2 * Real.pi * ω)) ∧
      ∀ θ : ℝ, (angularInversion (fun ω => charFun A (2 * Real.pi * ω)) θ).re =
        ∫ s in S, s * liftedEndpointDensity h r s θ := by
  let P := liftedRadialSliceCoefficient h r S
  have hK := integrable_liftedRadialOrderKernel_prod hh hr hb hS hSb
  have hP : Integrable P := hK.integral_prod_right
  have hCharP (ν : ℝ) : charFun A ν = (P ν : ℂ) := by
    calc
      _ = _ := hChar ν
      _ = ∫ s in S, (liftedRadialOrderKernel h r s ν : ℂ) := by
        apply setIntegral_congr_fun hS
        intro s hs
        have hu : 0 < r * s / h := div_pos (mul_pos hr (hSb hs).1) hh
        simp only [liftedRadialOrderKernel, if_pos hu, liftedRadialPrefactor,
          Complex.ofReal_mul, Complex.ofReal_div]
      _ = _ := integral_complex_ofReal
  have hScaled : (fun ω => charFun A (2 * Real.pi * ω)) = fun ω => (P (2 * Real.pi * ω) : ℂ) :=
    funext fun ω => hCharP _
  refine ⟨?_, fun θ => ?_⟩
  · rw [hScaled]
    have hPC : Integrable (fun ν => (P ν : ℂ)) := hP.ofReal
    exact hPC.comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
  rw [hScaled, angularInversion_re_of_even_real hP (liftedRadialSliceCoefficient_even h r S)]
  let F (s ν : ℝ) := Real.cos (ν * θ) * liftedRadialOrderKernel h r s ν
  have hMeas : Measurable (fun p : ℝ × ℝ => F p.1 p.2) :=
    (by fun_prop : Measurable (fun p : ℝ × ℝ => Real.cos (p.2 * θ))).mul
      (measurable_liftedRadialOrderKernel h r)
  have hF : Integrable (fun p : ℝ × ℝ => F p.1 p.2)
      (((volume : Measure ℝ).restrict S).prod ((volume : Measure ℝ).restrict (Ioi 0))) := by
    refine (hK.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).norm.mono'
      hMeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs (Real.cos (p.2 * θ))]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  calc
    _ = (1 / Real.pi) * ∫ ν in Ioi (0 : ℝ), ∫ s in S, F s ν := by
      congr 1
      apply integral_congr_ae (ae_of_all _ fun ν => ?_)
      exact (integral_const_mul _ _).symm
    _ = (1 / Real.pi) * ∫ s in S, ∫ ν in Ioi (0 : ℝ), F s ν := (congrArg _ (integral_integral_swap hF).symm)
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun hS
      intro s hs
      exact (liftedEndpointDensity_weight_eq_order_integral hh hr (hSb hs).1 θ).symm

theorem angularSlice_eq_withDensity_radialSlice {h r b : ℝ} (hh : 0 < h) (hr : 0 < r) (hb : 0 < b)
    (A : Measure ℝ) [IsFiniteMeasure A] {S : Set ℝ} (hS : MeasurableSet S)
    (hSb : S ⊆ Ioc 0 b)
    (hChar : ∀ ν : ℝ, charFun A ν =
      ((∫ s in S, s / h * Real.exp (-(r ^ 2 + s ^ 2) / (2 * h)) *
        besselIFirst |ν| (r * s / h)) : ℂ)) :
    A = (volume : Measure ℝ).withDensity (fun θ =>
      ENNReal.ofReal (∫ s in S, s * liftedEndpointDensity h r s θ)) := by
  obtain ⟨hInt, hEq⟩ := angularInversion_eq_real_radialSlice hh hr hb A hS hSb hChar
  simpa only [hEq] using measure_eq_withDensity_angularInversion A hInt

#print axioms besselIFirst_mono_arg
#print axioms integrable_liftedRadialOrderKernel_prod
#print axioms angularInversion_re_of_even_real
#print axioms angularInversion_eq_real_radialSlice
#print axioms angularSlice_eq_withDensity_radialSlice

end BrownianWinding

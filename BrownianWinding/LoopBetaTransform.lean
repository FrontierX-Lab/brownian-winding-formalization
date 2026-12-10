import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Complex MeasureTheory Set

private theorem beta_imaginary_pair {t : ℝ} (ht : 0 < t) :
    Complex.betaIntegral (1 + (t : ℂ) * I) (1 - (t : ℂ) * I) =
      ↑(Real.pi * t / Real.sinh (Real.pi * t)) := by
  let z : ℂ := (t : ℂ) * I
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ht.ne') I_ne_zero
  have hr₁ : 0 < (1 + z).re := by simp [z, Complex.mul_re]
  have hr₂ : 0 < (1 - z).re := by simp [z, Complex.mul_re]
  have hTwo : Gamma (2 : ℂ) = 1 := by
    simpa using Gamma_nat_eq_factorial 1
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.2 (mul_pos Real.pi_pos ht)
  change betaIntegral (1 + z) (1 - z) = _
  rw [betaIntegral_eq_Gamma_mul_div _ _ hr₁ hr₂, show 1 + z + (1 - z) = (2 : ℂ) by ring,
    hTwo, div_one, add_comm 1 z, Gamma_add_one z hz, mul_assoc, Gamma_mul_Gamma_one_sub]
  have hSin : sin ((Real.pi : ℂ) * z) = (Real.sinh (Real.pi * t) : ℂ) * I := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * I by simp [z, mul_assoc],
      sin_mul_I, ofReal_sinh]
  rw [hSin, ofReal_div, ofReal_mul]
  dsimp [z]
  field_simp [I_ne_zero, ofReal_ne_zero.2 hs.ne']

private noncomputable def logisticTime (s : ℝ) : ℝ :=
  Real.exp s / (1 + Real.exp s)

private theorem logisticTime_pos (s : ℝ) : 0 < logisticTime s := by
  unfold logisticTime
  positivity

private theorem logisticTime_lt_one (s : ℝ) : logisticTime s < 1 := by
  unfold logisticTime
  exact (div_lt_one (by positivity)).2 (by linarith)

private theorem logisticTime_injOn : InjOn logisticTime (univ : Set ℝ) := by
  have h : StrictMono logisticTime := by
    intro x y hxy
    unfold logisticTime
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [Real.exp_lt_exp.2 hxy]
  exact h.injective.injOn

private theorem logisticTime_image : logisticTime '' (univ : Set ℝ) = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨s, -, rfl⟩
    exact ⟨logisticTime_pos s, logisticTime_lt_one s⟩
  · intro hu
    have h0 : 0 < u := hu.1
    have h1 : 0 < 1 - u := sub_pos.mpr hu.2
    refine ⟨Real.log (u / (1 - u)), mem_univ _, ?_⟩
    rw [logisticTime, Real.exp_log (div_pos h0 h1)]
    field_simp [h1.ne']
    ring

private theorem logisticTime_hasDerivAt (s : ℝ) :
    HasDerivAt logisticTime (1 / (2 * (1 + Real.cosh s))) s := by
  unfold logisticTime
  have h := (Real.hasDerivAt_exp s).div
    ((hasDerivAt_const s (1 : ℝ)).add (Real.hasDerivAt_exp s)) (by positivity : 1 + Real.exp s ≠ 0)
  convert h using 1 <;> try rfl
  change 1 / (2 * (1 + Real.cosh s)) =
    (Real.exp s * (1 + Real.exp s) - Real.exp s * (0 + Real.exp s)) / (1 + Real.exp s) ^ 2
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp [Real.exp_ne_zero s]
  ring

private theorem betaWeight_logisticTime (s t : ℝ) :
    (logisticTime s : ℂ) ^ ((t : ℂ) * I) *
      (1 - (logisticTime s : ℂ)) ^ (-((t : ℂ) * I)) = Complex.exp ((s * t : ℝ) * I) := by
  let u := logisticTime s
  have h0 : 0 < u := logisticTime_pos s
  have h1 : 0 < 1 - u := sub_pos.mpr (logisticTime_lt_one s)
  have hRatio : u / (1 - u) = Real.exp s := by
    unfold u logisticTime
    field_simp
    ring
  have hLog : Real.log u - Real.log (1 - u) = s := by
    rw [← Real.log_div h0.ne' h1.ne', hRatio, Real.log_exp]
  change (u : ℂ) ^ ((t : ℂ) * I) * (1 - (u : ℂ)) ^ (-((t : ℂ) * I)) = _
  rw [← ofReal_one, ← ofReal_sub, cpow_def_of_ne_zero (ofReal_ne_zero.2 h0.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.2 h1.ne'), ← ofReal_log h0.le, ← ofReal_log h1.le, ← exp_add]
  congr 1
  rw [show (↑(Real.log u) : ℂ) * ((t : ℂ) * I) +
    (↑(Real.log (1 - u)) : ℂ) * (-((t : ℂ) * I)) =
        (↑(Real.log u - Real.log (1 - u)) : ℂ) * ((t : ℂ) * I) by push_cast; ring,
    hLog, ofReal_mul]
  ring

/-- Cosine transform of the symmetric weight from the integrated Yor kernel. -/
theorem cosine_integral_inv_one_add_cosh {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi (0 : ℝ), Real.cos (s * t) / (1 + Real.cosh s)) =
      Real.pi * t / Real.sinh (Real.pi * t) := by
  let g (u : ℝ) : ℂ := (u : ℂ) ^ ((t : ℂ) * I) * (1 - (u : ℂ)) ^ (-((t : ℂ) * I))
  let d (s : ℝ) : ℝ := 1 / (2 * (1 + Real.cosh s))
  let h (s : ℝ) : ℂ := (d s : ℂ) * Complex.exp ((s * t : ℝ) * I)
  let q (s : ℝ) : ℝ := d s * Real.cos (s * t)
  have hd (s : ℝ) : 0 ≤ d s := by unfold d; positivity
  have hDeriv (s : ℝ) (_ : s ∈ (univ : Set ℝ)) :
      HasDerivWithinAt logisticTime (d s) univ s := (logisticTime_hasDerivAt s).hasDerivWithinAt
  have hPoint : (fun s => |d s| • g (logisticTime s)) = h := by
    funext s
    rw [abs_of_nonneg (hd s)]
    simpa only [Complex.real_smul, g, h] using
      congrArg (fun v : ℂ => (d s : ℂ) * v) (betaWeight_logisticTime s t)
  have hB : betaIntegral (1 + (t : ℂ) * I) (1 - (t : ℂ) * I) = ∫ u in Ioo (0 : ℝ) 1, g u := by
    unfold betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp only [g, show 1 + (t : ℂ) * I - 1 = (t : ℂ) * I by ring,
      show 1 - (t : ℂ) * I - 1 = -((t : ℂ) * I) by ring]
  have hI : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    have h := betaIntegral_convergent (u := 1 + (t : ℂ) * I) (v := 1 - (t : ℂ) * I)
      (by simp [Complex.mul_re]) (by simp [Complex.mul_re])
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    simpa only [g, show 1 + (t : ℂ) * I - 1 = (t : ℂ) * I by ring,
      show 1 - (t : ℂ) * I - 1 = -((t : ℂ) * I) by ring] using h.mono_set Ioo_subset_Ioc_self
  have hEq : (∫ u in Ioo (0 : ℝ) 1, g u) = ∫ s, h s := by
    rw [← logisticTime_image,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hDeriv logisticTime_injOn,
      hPoint, Measure.restrict_univ]
  have hInt : Integrable h := by
    rw [← logisticTime_image, integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ hDeriv logisticTime_injOn, hPoint, integrableOn_univ] at hI
    exact hI
  have hRe (s : ℝ) : (h s).re = q s := by
    dsimp [h, q]
    rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im]
  have hq : Integrable q := hInt.re.congr (ae_of_all _ hRe)
  have hEven (s : ℝ) : q (-s) = q s := by
    dsimp [q, d]
    rw [Real.cosh_neg, neg_mul, Real.cos_neg]
  have hTotal : (∫ s, q s) = 2 * (∫ s in Ioi (0 : ℝ), q s) := by
    have hneg : (∫ s in Ioi (0 : ℝ), q s) = ∫ s in Iic (0 : ℝ), q s := by
      simpa only [neg_zero, hEven] using integral_comp_neg_Ioi (0 : ℝ) q
    rw [← integral_add_compl measurableSet_Ioi hq, compl_Ioi, ← hneg]
    ring
  have hValue := congrArg Complex.re ((hB.trans hEq).symm.trans (beta_imaginary_pair ht))
  have hIntegralRe : (∫ s, h s).re = ∫ s, (h s).re := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hInt).symm
  rw [hIntegralRe, ofReal_re] at hValue
  simp only [hRe] at hValue
  have hScale :
      (∫ s in Ioi (0 : ℝ), Real.cos (s * t) / (1 + Real.cosh s)) =
        2 * (∫ s in Ioi (0 : ℝ), q s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp [q, d]
    field_simp [show 1 + Real.cosh s ≠ 0 by positivity] <;> ring
  exact hScale.trans (hTotal.symm.trans hValue)

#print axioms cosine_integral_inv_one_add_cosh

end BrownianWinding

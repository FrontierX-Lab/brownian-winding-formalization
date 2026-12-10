import BrownianWinding.LiftedChartPower

namespace BrownianWinding

open Filter
open scoped Topology

private noncomputable def cartesianDot (z d : ℂ) : ℝ := z.re * d.re + z.im * d.im

private theorem normSq_complexLine (z d : ℂ) (t : ℝ) :
    Complex.normSq (complexLine z d t) =
      Complex.normSq z + 2 * t * cartesianDot z d + t ^ 2 * Complex.normSq d := by
  simp only [complexLine, cartesianDot, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add]
  ring

private theorem cartesianDot_complexLine (z d : ℂ) (t : ℝ) :
    cartesianDot (complexLine z d t) d = cartesianDot z d + t * Complex.normSq d := by
  simp only [complexLine, cartesianDot, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add]
  ring

private theorem hasDerivAt_normSq_complexLine (z d : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.normSq (complexLine z d u))
      (2 * cartesianDot (complexLine z d t) d) t := by
  have hLinear := ((hasDerivAt_id t).mul_const (2 * cartesianDot z d)).const_add (Complex.normSq z)
  have hQuadratic := ((hasDerivAt_id t).pow 2).mul_const (Complex.normSq d)
  convert hLinear.add hQuadratic using 1
  · funext u
    rw [normSq_complexLine]
    simp only [Pi.add_apply, Pi.pow_apply, id_eq] <;> ring
  · simp only [cartesianDot_complexLine, id_eq]
    norm_num <;> ring

private theorem hasDerivAt_normSq_complexLine_derivative (z d : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => 2 * cartesianDot (complexLine z d u) d) (2 * Complex.normSq d) t := by
  have h := (((hasDerivAt_id t).mul_const (Complex.normSq d)).const_add (cartesianDot z d)).const_mul 2
  convert h using 1
  · funext u
    simp only [cartesianDot_complexLine, id_eq]
  · ring

private theorem hasDerivAt_radialPowerProduct_secondAlong {conjugated : Bool} {c z d : ℂ} (a : ℝ)
    (hz : angularChartCoordinate conjugated z / angularChartCoordinate conjugated c ∈ Complex.slitPlane)
    {G G' : ℝ → ℝ} {g₂ : ℝ} (hG : ∀ u, HasDerivAt G (G' u) u)
    (hG' : HasDerivAt G' g₂ (Complex.normSq z)) :
    HasDerivAt (deriv (fun t : ℝ => angularChartPower conjugated c a (complexLine z d t) *
      (G (Complex.normSq (complexLine z d t)) : ℂ)))
      (angularChartPowerSecond conjugated c a z * (angularChartCoordinate conjugated d) ^ 2 *
        (G (Complex.normSq z) : ℂ) +
        2 * (angularChartPowerFirst conjugated c a z * angularChartCoordinate conjugated d) *
          ((G' (Complex.normSq z) * (2 * cartesianDot z d) : ℝ) : ℂ) +
        angularChartPower conjugated c a z *
          ((g₂ * (2 * cartesianDot z d) ^ 2 + G' (Complex.normSq z) * (2 * Complex.normSq d) : ℝ) : ℂ)) 0 := by
  let A := angularChartCoordinate conjugated
  let F (t : ℝ) := angularChartPower conjugated c a (complexLine z d t)
  let D (t : ℝ) := angularChartPowerFirst conjugated c a (complexLine z d t) * A d
  let S (t : ℝ) := Complex.normSq (complexLine z d t)
  let R (t : ℝ) := 2 * cartesianDot (complexLine z d t) d
  let H (t : ℝ) : ℂ := G (S t)
  let H' (t : ℝ) : ℂ := (G' (S t) * R t : ℝ)
  have hS (t : ℝ) : HasDerivAt S (R t) t := hasDerivAt_normSq_complexLine z d t
  have hH (t : ℝ) : HasDerivAt H (H' t) t := ((hG (S t)).comp t (hS t)).ofReal_comp
  have hD : HasDerivAt D (angularChartPowerSecond conjugated c a z * (A d) ^ 2) 0 := by
    convert (hasDerivAt_angularChartPowerFirst_complexLine (d := d) a hz).mul_const (A d) using 1
    ring
  have hF : HasDerivAt F (D 0) 0 :=
    hasDerivAt_angularChartPower_complexLine a (by simpa using hz)
  have hG'₀ : HasDerivAt G' g₂ (S 0) := by simpa only [S, complexLine_zero] using hG'
  have hH' : HasDerivAt H' ((g₂ * (R 0) ^ 2 + G' (S 0) * (2 * Complex.normSq d) : ℝ) : ℂ) 0 := by
    have hR : HasDerivAt R (2 * Complex.normSq d) 0 := hasDerivAt_normSq_complexLine_derivative z d 0
    have h : HasDerivAt H' ((g₂ * R 0 * R 0 + G' (S 0) * (2 * Complex.normSq d) : ℝ) : ℂ) 0 := by
      simpa only [H', Function.comp_def, Pi.mul_apply] using ((hG'₀.comp 0 (hS 0)).mul hR).ofReal_comp
    simpa only [pow_two, mul_assoc] using h
  have hDerivEq : deriv (fun t : ℝ => F t * H t) =ᶠ[𝓝 0] fun t => D t * H t + F t * H' t := by
    filter_upwards [eventually_complexLine_mem_angularChart (d := d) hz] with t ht
    exact ((hasDerivAt_angularChartPower_complexLine a ht).mul (hH t)).deriv
  have h := ((hD.mul (hH 0)).add (hF.mul hH')).congr_of_eventuallyEq hDerivEq
  convert h using 1
  simp only [A, F, D, S, R, H, H', complexLine_zero]
  ring

/-- The exact Cartesian Laplacian of a radial profile times either normalized angular power. -/
theorem cartesianLaplacian_radial_angularChartPower {conjugated : Bool} {c z : ℂ} (a : ℝ)
    (hz : angularChartCoordinate conjugated z / angularChartCoordinate conjugated c ∈ Complex.slitPlane)
    {G G' : ℝ → ℝ} {g₂ : ℝ} (hG : ∀ u, HasDerivAt G (G' u) u)
    (hG' : HasDerivAt G' g₂ (Complex.normSq z)) :
    cartesianLaplacian (fun u : ℂ => angularChartPower conjugated c a u * (G (Complex.normSq u) : ℂ)) z =
      angularChartPower conjugated c a z *
        ((4 * Complex.normSq z * g₂ + 4 * (a + 1) * G' (Complex.normSq z) : ℝ) : ℂ) := by
  let A := angularChartCoordinate conjugated
  let F := angularChartPower conjugated c a z
  let D := angularChartPowerFirst conjugated c a z
  let E := angularChartPowerSecond conjugated c a z
  let S := Complex.normSq z
  have hDot₁ : cartesianDot z 1 = z.re := by simp [cartesianDot]
  have hDotI : cartesianDot z Complex.I = z.im := by simp [cartesianDot]
  have hNorm₁ : Complex.normSq (1 : ℂ) = 1 := by simp [Complex.normSq_apply]
  have hNormI : Complex.normSq Complex.I = 1 := by simp [Complex.normSq_apply]
  have hS : ((z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2) = (S : ℂ) := by
    simp only [S, Complex.normSq_apply, Complex.ofReal_add, Complex.ofReal_mul, pow_two]
  have hCoord : (z.re : ℂ) + (z.im : ℂ) * A Complex.I = A z := by
    simpa only [angularChartCoordinate_one, mul_one] using angularChartCoordinate_re_add_im conjugated z
  have hEuler : D * A z = (a : ℂ) * F := angularChartPowerFirst_mul_coordinate a hz
  unfold cartesianLaplacian
  rw [(hasDerivAt_radialPowerProduct_secondAlong (d := (1 : ℂ)) a hz hG hG').deriv,
    (hasDerivAt_radialPowerProduct_secondAlong (d := Complex.I) a hz hG hG').deriv]
  simp only [angularChartCoordinate_one, angularChartCoordinate_I_sq, hDot₁, hDotI, hNorm₁, hNormI,
    one_pow, mul_one]
  change E * (G S : ℂ) + 2 * D * ((G' S * (2 * z.re) : ℝ) : ℂ) +
    F * ((g₂ * (2 * z.re) ^ 2 + G' S * 2 : ℝ) : ℂ) +
      (E * -1 * (G S : ℂ) + 2 * (D * A Complex.I) * ((G' S * (2 * z.im) : ℝ) : ℂ) +
        F * ((g₂ * (2 * z.im) ^ 2 + G' S * 2 : ℝ) : ℂ)) = _
  calc
    _ = F * ((4 * S * g₂ + 4 * G' S : ℝ) : ℂ) +
        4 * (G' S : ℂ) * D * ((z.re : ℂ) + (z.im : ℂ) * A Complex.I) := by
      push_cast
      rw [← hS]
      ring
    _ = _ := by
      rw [hCoord, mul_assoc (4 * (G' S : ℂ)) D (A z), hEuler]
      push_cast
      ring

end BrownianWinding

#print axioms BrownianWinding.cartesianLaplacian_radial_angularChartPower

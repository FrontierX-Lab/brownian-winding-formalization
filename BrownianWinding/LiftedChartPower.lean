import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Filter
open ComplexConjugate
open scoped Topology

/-- The normalized holomorphic power on the slit coordinate `z / c`. -/
noncomputable def normalizedComplexPower (c : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  (z / c) ^ (a : ℂ)

/-- Steps shorter than the starting radius lie in the normalized principal chart. -/
theorem normalizedRatio_mem_slitPlane_of_norm_sub_lt {c z : ℂ} (hz : ‖z - c‖ < ‖c‖) :
    z / c ∈ Complex.slitPlane := by
  have hc : 0 < ‖c‖ := (norm_nonneg (z - c)).trans_lt hz
  have hc₀ : c ≠ 0 := norm_pos_iff.mp hc
  have heq : z / c - 1 = (z - c) / c := by field_simp [hc₀]
  have hClose : ‖z / c - 1‖ < 1 := by
    rw [heq, norm_div]
    exact (div_lt_one hc).2 hz
  have h := Complex.mem_slitPlane_of_norm_lt_one hClose
  rwa [show 1 + (z / c - 1) = z / c by ring] at h

theorem hasDerivAt_normalizedComplexPower {c z : ℂ} (a : ℝ)
    (hz : z / c ∈ Complex.slitPlane) :
    HasDerivAt (normalizedComplexPower c a) ((a : ℂ) * normalizedComplexPower c a z / z) z := by
  have hRatio := Complex.slitPlane_ne_zero hz
  have hc : c ≠ 0 := fun he => hRatio (by simp [he])
  have hz₀ : z ≠ 0 := fun he => hRatio (by simp [he])
  have hDeriv := ((hasDerivAt_id z).div_const c).cpow_const (c := (a : ℂ)) hz
  have hCoeff : (a : ℂ) * normalizedComplexPower c a z / z =
      (a : ℂ) * (z / c) ^ ((a : ℂ) - 1) * (1 / c) := by
    unfold normalizedComplexPower
    rw [Complex.cpow_sub _ _ hRatio, Complex.cpow_one]
    field_simp [hc, hz₀] <;> ring
  convert hDeriv using 1
  · funext u
    simp only [normalizedComplexPower, id_eq]
  · simpa only [id_eq] using hCoeff

theorem hasDerivAt_normalizedComplexPower_derivative {c z : ℂ} (a : ℝ)
    (hz : z / c ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ => (a : ℂ) * normalizedComplexPower c a u / u)
      ((a : ℂ) * ((a : ℂ) - 1) * normalizedComplexPower c a z / z ^ 2) z := by
  have hz₀ : z ≠ 0 := fun he => Complex.slitPlane_ne_zero hz (by simp [he])
  have h := ((hasDerivAt_normalizedComplexPower a hz).const_mul (a : ℂ)).div
    (hasDerivAt_id z) hz₀
  have hCoeff : (a : ℂ) * ((a : ℂ) - 1) * normalizedComplexPower c a z / z ^ 2 =
      ((a : ℂ) * ((a : ℂ) * normalizedComplexPower c a z / z) * z -
        (a : ℂ) * normalizedComplexPower c a z * 1) / z ^ 2 := by
    field_simp [hz₀] <;> ring
  convert h using 1
  · funext u
    simp only [Pi.div_apply, id_eq]
  · simpa only [id_eq] using hCoeff

/-- Conjugation is the real-linear angular coordinate for a negative Fourier parameter. -/
noncomputable def angularChartCoordinate (conjugated : Bool) : ℂ →L[ℝ] ℂ :=
  if conjugated then Complex.conjCLE.toContinuousLinearMap else ContinuousLinearMap.id ℝ ℂ

@[simp] theorem angularChartCoordinate_one (conjugated : Bool) :
    angularChartCoordinate conjugated 1 = 1 := by
  cases conjugated <;> simp [angularChartCoordinate, Complex.conjCLE_apply]

@[simp] theorem angularChartCoordinate_I_sq (conjugated : Bool) :
    (angularChartCoordinate conjugated Complex.I) ^ 2 = -1 := by
  cases conjugated <;> simp [angularChartCoordinate, Complex.conjCLE_apply, Complex.conj_I, Complex.I_sq]

theorem angularChartCoordinate_re_add_im (conjugated : Bool) (z : ℂ) :
    (z.re : ℂ) * angularChartCoordinate conjugated 1 +
      (z.im : ℂ) * angularChartCoordinate conjugated Complex.I = angularChartCoordinate conjugated z := by
  let A := angularChartCoordinate conjugated
  change (z.re : ℂ) * A 1 + (z.im : ℂ) * A Complex.I = A z
  calc
    _ = A (z.re • (1 : ℂ) + z.im • Complex.I) := by
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    _ = _ := by rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]

/-- The complex line with real parameter, used for Cartesian directions. -/
noncomputable def complexLine (z d : ℂ) (t : ℝ) : ℂ := z + (t : ℂ) * d

@[simp] theorem complexLine_zero (z d : ℂ) : complexLine z d 0 = z := by
  simp [complexLine]

theorem angularChartCoordinate_complexLine (conjugated : Bool) (z d : ℂ) (t : ℝ) :
    angularChartCoordinate conjugated (complexLine z d t) =
      complexLine (angularChartCoordinate conjugated z) (angularChartCoordinate conjugated d) t := by
  simp only [complexLine, ← Complex.real_smul, map_add, map_smul]

private theorem hasDerivAt_complexLine_comp {f : ℂ → ℂ} {f' z d : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (complexLine z d t)) :
    HasDerivAt (fun u : ℝ => f (complexLine z d u)) (f' * d) t := by
  have hLine : HasDerivAt (fun u : ℂ => z + u * d) d (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const d).const_add z
  exact (hf.comp (t : ℂ) hLine).comp_ofReal

/-- The two local powers used for positive and negative angular frequencies. -/
noncomputable def angularChartPower (conjugated : Bool) (c : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  normalizedComplexPower (angularChartCoordinate conjugated c) a (angularChartCoordinate conjugated z)

theorem angularChartCoordinate_ratio_mem_slitPlane {c z : ℂ} (conjugated : Bool)
    (hz : z / c ∈ Complex.slitPlane) :
    angularChartCoordinate conjugated z / angularChartCoordinate conjugated c ∈ Complex.slitPlane := by
  cases conjugated
  · exact hz
  · change conj z / conj c ∈ Complex.slitPlane
    rw [← map_div₀ (starRingEnd ℂ) z c, Complex.mem_slitPlane_iff]
    simpa only [Complex.conj_re, Complex.conj_im, neg_ne_zero] using
      (Complex.mem_slitPlane_iff.1 hz)

/-- The normalized power has the prescribed signed phase and radial exponent. -/
theorem angularChartPower_eq_signed_exp {c z : ℂ} (ξ : ℝ) (hz : z / c ∈ Complex.slitPlane) :
    angularChartPower (decide (ξ < 0)) c |ξ| z =
      Complex.exp ((↑(|ξ| * Real.log ‖z / c‖) : ℂ) + ↑(ξ * Complex.arg (z / c)) * Complex.I) := by
  by_cases hξ : ξ < 0
  · rw [decide_eq_true hξ]
    change normalizedComplexPower (conj c) |ξ| (conj z) = _
    have hRatio : conj z / conj c ≠ 0 :=
      Complex.slitPlane_ne_zero (angularChartCoordinate_ratio_mem_slitPlane true hz)
    unfold normalizedComplexPower
    rw [Complex.cpow_def_of_ne_zero hRatio, ← map_div₀ (starRingEnd ℂ) z c,
      Complex.log_conj _ (Complex.mem_slitPlane_iff_arg.1 hz).1]
    apply congrArg Complex.exp
    rw [← Complex.re_add_im (Complex.log (z / c)), map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.log_re, Complex.log_im,
      abs_of_neg hξ]
    push_cast
    ring
  · rw [decide_eq_false hξ]
    change normalizedComplexPower c |ξ| z = _
    unfold normalizedComplexPower
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz)]
    apply congrArg Complex.exp
    rw [← Complex.re_add_im (Complex.log (z / c)), Complex.log_re, Complex.log_im,
      abs_of_nonneg (le_of_not_gt hξ)]
    push_cast
    ring

noncomputable def angularChartPowerFirst (conjugated : Bool) (c : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * angularChartPower conjugated c a z / angularChartCoordinate conjugated z

noncomputable def angularChartPowerSecond (conjugated : Bool) (c : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * ((a : ℂ) - 1) * angularChartPower conjugated c a z /
    (angularChartCoordinate conjugated z) ^ 2

theorem angularChartPowerFirst_mul_coordinate {conjugated : Bool} {c z : ℂ} (a : ℝ)
    (hz : angularChartCoordinate conjugated z / angularChartCoordinate conjugated c ∈ Complex.slitPlane) :
    angularChartPowerFirst conjugated c a z * angularChartCoordinate conjugated z =
      (a : ℂ) * angularChartPower conjugated c a z := by
  have hz₀ : angularChartCoordinate conjugated z ≠ 0 :=
    fun he => Complex.slitPlane_ne_zero hz (by simp [he])
  exact div_mul_cancel₀ _ hz₀

theorem hasDerivAt_angularChartPower_complexLine {conjugated : Bool} {c z d : ℂ} {t : ℝ} (a : ℝ)
    (hz : angularChartCoordinate conjugated (complexLine z d t) /
      angularChartCoordinate conjugated c ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℝ => angularChartPower conjugated c a (complexLine z d u))
      (angularChartPowerFirst conjugated c a (complexLine z d t) * angularChartCoordinate conjugated d) t := by
  let A := angularChartCoordinate conjugated
  rw [angularChartCoordinate_complexLine] at hz
  simpa only [angularChartPower, angularChartPowerFirst, angularChartCoordinate_complexLine] using
    (hasDerivAt_complexLine_comp (d := A d) (z := A z) (t := t)
      (hasDerivAt_normalizedComplexPower a hz))

theorem eventually_complexLine_mem_angularChart {conjugated : Bool} {c z d : ℂ}
    (hz : angularChartCoordinate conjugated z / angularChartCoordinate conjugated c ∈ Complex.slitPlane) :
    ∀ᶠ t : ℝ in 𝓝 0, angularChartCoordinate conjugated (complexLine z d t) /
      angularChartCoordinate conjugated c ∈ Complex.slitPlane := by
  let A := angularChartCoordinate conjugated
  have hLine : Continuous (complexLine z d) := by unfold complexLine; fun_prop
  have hC : Continuous (fun t : ℝ => A (complexLine z d t) / A c) :=
    (A.continuous.comp hLine).div_const _
  exact hC.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using hz))

theorem hasDerivAt_angularChartPowerFirst_complexLine {conjugated : Bool} {c z d : ℂ} (a : ℝ)
    (hz : angularChartCoordinate conjugated z / angularChartCoordinate conjugated c ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℝ => angularChartPowerFirst conjugated c a (complexLine z d u))
      (angularChartPowerSecond conjugated c a z * angularChartCoordinate conjugated d) 0 := by
  let A := angularChartCoordinate conjugated
  have hAt : complexLine (A z) (A d) 0 / A c ∈ Complex.slitPlane := by simpa using hz
  simpa only [angularChartPowerFirst, angularChartPowerSecond, angularChartPower,
    angularChartCoordinate_complexLine, complexLine_zero] using
      (hasDerivAt_complexLine_comp (d := A d) (z := A z) (t := (0 : ℝ))
        (hasDerivAt_normalizedComplexPower_derivative a hAt))

theorem hasDerivAt_deriv_angularChartPower_complexLine {conjugated : Bool} {c z d : ℂ} (a : ℝ)
    (hz : angularChartCoordinate conjugated z / angularChartCoordinate conjugated c ∈ Complex.slitPlane) :
    HasDerivAt (deriv (fun t : ℝ => angularChartPower conjugated c a (complexLine z d t)))
      (angularChartPowerSecond conjugated c a z * (angularChartCoordinate conjugated d) ^ 2) 0 := by
  let A := angularChartCoordinate conjugated
  have hNear := eventually_complexLine_mem_angularChart (d := d) hz
  have hEq : deriv (fun t : ℝ => angularChartPower conjugated c a (complexLine z d t)) =ᶠ[𝓝 0]
      (fun t : ℝ => angularChartPowerFirst conjugated c a (complexLine z d t) * A d) := by
    filter_upwards [hNear] with t ht
    exact (hasDerivAt_angularChartPower_complexLine a ht).deriv
  have h := ((hasDerivAt_angularChartPowerFirst_complexLine (d := d) a hz).mul_const (A d)).congr_of_eventuallyEq hEq
  convert h using 1
  ring

/-- The sum of the two real second partial derivatives at a complex point. -/
noncomputable def cartesianLaplacian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv (fun t : ℝ => f (complexLine z 1 t))) 0 +
    deriv (deriv (fun t : ℝ => f (complexLine z Complex.I t))) 0

theorem cartesianLaplacian_angularChartPower_eq_zero {conjugated : Bool} {c z : ℂ} (a : ℝ)
    (hz : angularChartCoordinate conjugated z / angularChartCoordinate conjugated c ∈ Complex.slitPlane) :
    cartesianLaplacian (angularChartPower conjugated c a) z = 0 := by
  unfold cartesianLaplacian
  rw [(hasDerivAt_deriv_angularChartPower_complexLine (d := (1 : ℂ)) a hz).deriv,
    (hasDerivAt_deriv_angularChartPower_complexLine (d := Complex.I) a hz).deriv,
    angularChartCoordinate_one, angularChartCoordinate_I_sq]
  ring

end BrownianWinding

#print axioms BrownianWinding.hasDerivAt_normalizedComplexPower
#print axioms BrownianWinding.hasDerivAt_normalizedComplexPower_derivative
#print axioms BrownianWinding.angularChartPower_eq_signed_exp
#print axioms BrownianWinding.cartesianLaplacian_angularChartPower_eq_zero

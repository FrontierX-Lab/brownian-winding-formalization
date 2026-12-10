import BrownianWinding.AnnularChartDerivatives
import BrownianWinding.BackwardChartGaussianBound
import BrownianWinding.CartesianDirectionalPolynomial
import BrownianWinding.LiftedBackwardChartTest
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace BrownianWinding

open MeasureTheory Set
open scoped NNReal

private def chartTimeDirection : ℝ × ℂ × ℂ := (1, 0, 0)

private noncomputable def chartSpaceDirection : ℂ →L[ℝ] (ℝ × ℂ × ℂ) :=
  (0 : ℂ →L[ℝ] ℝ).prod ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ))

@[simp] private theorem chartSpaceDirection_apply (d : ℂ) : chartSpaceDirection d = (0, 0, d) := rfl

private theorem centeredChart_contDiffAt_zero {ξ q T t : ℝ} {z : ℂ}
    (hq : 0 ≤ q) (ht : t ≤ T) (hz : 0 < ‖z‖) (m : ℕ) :
    ContDiffAt ℝ m (centeredLiftedBackwardLaplaceChart ξ q T) (t, z, 0) := by
  have hA : 0 ≤ 2 * q * (T - t) := mul_nonneg (by positivity) (sub_nonneg.2 ht)
  apply contDiffAt_centeredLiftedBackwardLaplaceChart (by unfold laplaceDenom; linarith only [hA])
  simpa using hz

private theorem iteratedDeriv_chart_time_basis {ξ q T t : ℝ} {z : ℂ}
    (hq : 0 ≤ q) (ht : t ≤ T) (hz : 0 < ‖z‖) :
    deriv (fun u : ℝ => centeredLiftedBackwardLaplaceChart ξ q T (t + u, z, 0)) 0 =
      fderiv ℝ (centeredLiftedBackwardLaplaceChart ξ q T) (t, z, 0) chartTimeDirection := by
  have hAt : ContDiffAt ℝ (1 : ℕ)
      (centeredLiftedBackwardLaplaceChart ξ q T) ((t, z, 0) + (0 : ℝ) • chartTimeDirection) := by
    simpa using centeredChart_contDiffAt_zero (ξ := ξ) hq ht hz 1
  simpa [chartTimeDirection, smul_eq_mul, iteratedDeriv_one, iteratedFDeriv_one_apply] using
    iteratedDeriv_affineSegment hAt

private theorem iteratedDeriv_chart_space_second {ξ q T t : ℝ} {z : ℂ}
    (hq : 0 ≤ q) (ht : t ≤ T) (hz : 0 < ‖z‖) (d : ℂ) :
    deriv (deriv (fun u : ℝ => centeredLiftedBackwardLaplaceChart ξ q T (t, z, complexLine 0 d u))) 0 =
      secondDerivativeEntry (iteratedFDeriv ℝ 2 (centeredLiftedBackwardLaplaceChart ξ q T) (t, z, 0))
        (chartSpaceDirection d) (chartSpaceDirection d) := by
  have hAt : ContDiffAt ℝ (2 : ℕ) (centeredLiftedBackwardLaplaceChart ξ q T)
      ((t, z, 0) + (0 : ℝ) • chartSpaceDirection d) := by
    simpa using centeredChart_contDiffAt_zero (ξ := ξ) hq ht hz 2
  have H := iteratedDeriv_affineSegment hAt
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one] at H
  simpa only [zero_smul, add_zero, secondDerivativeEntry_same, chartSpaceDirection_apply,
    Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, complexLine, Complex.real_smul] using H

private theorem centeredChart_heat_derivative_entries {ξ q T t : ℝ} {z : ℂ}
    (hq : 0 ≤ q) (ht : t ≤ T) (hz : 0 < ‖z‖) :
    let F := centeredLiftedBackwardLaplaceChart ξ q T
    let dTime := fderiv ℝ F (t, z, 0) chartTimeDirection
    let H := iteratedFDeriv ℝ 2 F (t, z, 0)
    dTime + (1 / 2 : ℝ) • (secondDerivativeEntry H (chartSpaceDirection 1) (chartSpaceDirection 1) +
      secondDerivativeEntry H (chartSpaceDirection Complex.I) (chartSpaceDirection Complex.I)) = 0 := by
  let F := centeredLiftedBackwardLaplaceChart ξ q T
  let L := cartesianLaplacian (fun d => F (t, z, d)) 0
  have hLine : HasDerivAt (fun u : ℝ => t + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hHeat := centeredLiftedBackwardLaplaceChart_heat (ξ := ξ) (d := (0 : ℂ)) hq ht
    (by simpa using hz)
  have hTime : fderiv ℝ F (t, z, 0) chartTimeDirection = -(L / 2) := by
    have hAt : HasDerivAt (fun s => F (s, z, 0)) (-(L / 2)) (t + 0) := by
      simpa [F, L] using hHeat
    have h := (hAt.scomp 0 hLine).deriv
    have hd := iteratedDeriv_chart_time_basis (ξ := ξ) hq ht hz
    rw [← hd]
    simpa [F, L, Function.comp_def] using h
  let H := iteratedFDeriv ℝ 2 F (t, z, 0)
  have hLap : L = secondDerivativeEntry H (chartSpaceDirection 1) (chartSpaceDirection 1) +
      secondDerivativeEntry H (chartSpaceDirection Complex.I) (chartSpaceDirection Complex.I) := by
    dsimp only [L, F, cartesianLaplacian]
    rw [iteratedDeriv_chart_space_second hq ht hz 1, iteratedDeriv_chart_space_second hq ht hz Complex.I]
  dsimp only
  rw [hTime, ← hLap]
  rw [Complex.real_smul]
  push_cast
  ring

private theorem centeredChart_time_derivWithin {ξ q T t v : ℝ} {z : ℂ}
    (hq : 0 ≤ q) (ht : t ≤ T) (hz : 0 < ‖z‖) :
    iteratedDerivWithin 1 (fun u : ℝ => centeredLiftedBackwardLaplaceChart ξ q T (t - u * v, z, 0))
      (Icc 0 1) 0 = -(v • fderiv ℝ (centeredLiftedBackwardLaplaceChart ξ q T) (t, z, 0) chartTimeDirection) := by
  have h := iteratedDerivWithin_affineSegment_zero
    (d := (-v) • chartTimeDirection) (centeredChart_contDiffAt_zero (ξ := ξ) hq ht hz 1)
  rw [iteratedFDeriv_one_apply, map_smul, neg_smul] at h
  simpa [chartTimeDirection, sub_eq_add_neg, smul_eq_mul] using h

private theorem centeredChart_space_derivWithin {ξ q T t : ℝ} {z : ℂ}
    (hq : 0 ≤ q) (ht : t ≤ T) (hz : 0 < ‖z‖) (d : ℂ) (m : ℕ) :
    iteratedDerivWithin m (fun u : ℝ => centeredLiftedBackwardLaplaceChart ξ q T (t, z, u • d))
      (Icc 0 1) 0 = iteratedFDeriv ℝ m (centeredLiftedBackwardLaplaceChart ξ q T) (t, z, 0)
        (fun _ => chartSpaceDirection d) := by
  simpa using iteratedDerivWithin_affineSegment_zero (d := chartSpaceDirection d)
    (centeredChart_contDiffAt_zero (ξ := ξ) hq ht hz m)

private theorem norm_fderiv_eval_le {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : X → E) (p e : X) (he : ‖e‖ = 1) :
    ‖fderiv ℝ F p e‖ ≤ ‖iteratedFDeriv ℝ 1 F p‖ := by
  simpa [iteratedFDeriv_one_apply, he] using (iteratedFDeriv ℝ 1 F p).le_opNorm (fun _ => e)

private theorem norm_second_entry_le {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) E) (d e : X) (hd : ‖d‖ = 1) (he : ‖e‖ = 1) :
    ‖secondDerivativeEntry H d e‖ ≤ ‖H‖ := by
  simpa [secondDerivativeEntry, Fin.prod_univ_two, hd, he] using H.le_opNorm (Fin.cons d (fun _ => e))

/-- The exact transported chart change for a physical step, extended to all displacements. -/
noncomputable def liftedBackwardChartIncrement (ξ q T a b : ℝ) (z : ℂ) (θ : ℝ) (d : ℂ) : ℂ :=
  liftedBackwardTest ξ q T (b, z + d, θ + Complex.arg ((z + d) / z)) - liftedBackwardTest ξ q T (a, z, θ)

private theorem measurable_liftedBackwardChartIncrement (ξ q T a b : ℝ) (z : ℂ) (θ : ℝ) :
    Measurable (liftedBackwardChartIncrement ξ q T a b z θ) := by
  have hMoved : Measurable (fun d : ℂ => z + d) := measurable_const.add measurable_id
  have hAngle : Measurable (fun d : ℂ => θ + Complex.arg ((z + d) / z)) :=
    measurable_const.add (Complex.measurable_arg.comp (hMoved.div measurable_const))
  exact ((measurable_liftedBackwardTest ξ q T).comp
    (measurable_const.prodMk (hMoved.prodMk hAngle))).sub measurable_const

private theorem norm_integral_liftedBackwardChartIncrement_angle (μ : Measure ℂ)
    (ξ q T a b : ℝ) (z : ℂ) (θ : ℝ) :
    ‖∫ d, liftedBackwardChartIncrement ξ q T a b z θ d ∂μ‖ =
      ‖∫ d, liftedBackwardChartIncrement ξ q T a b z 0 d ∂μ‖ := by
  let e := Complex.exp ((↑(ξ * θ) : ℂ) * Complex.I)
  have h0 : liftedBackwardTest ξ q T (a, z, θ) = e * liftedBackwardTest ξ q T (a, z, 0) := by
    simpa only [add_zero, e] using liftedBackwardTest_angle_add ξ q T a z θ 0
  have hChange (d : ℂ) : liftedBackwardChartIncrement ξ q T a b z θ d =
      e * liftedBackwardChartIncrement ξ q T a b z 0 d := by
    unfold liftedBackwardChartIncrement
    rw [liftedBackwardTest_angle_add, h0]
    simp only [zero_add, e, mul_sub]
  have he : ‖e‖ = 1 := by simp [e, Complex.norm_exp, Complex.mul_re]
  simp_rw [hChange]
  rw [integral_const_mul, norm_mul, he, one_mul]

/-- The stopped lifted test has uniform Gaussian drift of order `v^(3/2) + v²`
on each positive annulus, for every signed Fourier parameter and angle. -/
theorem exists_liftedBackwardChartIncrement_gaussian_bound (ξ : ℝ)
    {q T ε M : ℝ} (hq : 0 < q) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ A ≥ 0, ∃ D ≥ 0, ∀ (v : ℝ≥0) (t : ℝ), 0 ≤ t - (v : ℝ) → t ≤ T →
      ∀ (z : ℂ) (θ : ℝ), ε ≤ ‖z‖ → ‖z‖ ≤ M →
        ‖∫ d, liftedBackwardChartIncrement ξ q T (t - (v : ℝ)) t z θ d ∂gaussianIncrement v‖ ≤
          A * (Real.sqrt (v : ℝ)) ^ 3 + D * (v : ℝ) ^ 2 := by
  let F := centeredLiftedBackwardLaplaceChart ξ q T
  let B := liftedBackwardTest ξ q T
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨K, hK, hGlobal⟩ := exists_liftedBackwardTest_bound ξ hq hT
  obtain ⟨C₁, hC₁, hFirst⟩ := exists_centeredLiftedBackwardLaplaceChart_derivative_bound
    (T := T) (R := M) ξ hq.le hε 1
  obtain ⟨C₂, hC₂, hSecond⟩ := exists_centeredLiftedBackwardLaplaceChart_derivative_bound
    (T := T) (R := M) ξ hq.le hε 2
  obtain ⟨Cₜ, hCₜ, hTime⟩ := exists_uniform_centeredChart_backwardTime_derivative
    (T := T) (M := M) ξ hq.le hε 2
  obtain ⟨Cₛ, hCₛ, hSpace⟩ := exists_uniform_centeredChart_spatial_derivative
    (T := T) (M := M) ξ hq.le hε 3
  let M₃ := ∫ d : ℂ, ‖d‖ ^ 3 ∂gaussianIncrement 1
  let M₄ := ∫ d : ℂ, ‖d‖ ^ 4 ∂gaussianIncrement 1
  have hM₃ : 0 ≤ M₃ := integral_nonneg (fun _ => by positivity)
  have hM₄ : 0 ≤ M₄ := integral_nonneg (fun _ => by positivity)
  let Q := (2 * K + T * C₁) * r⁻¹ ^ 4 + (2 * C₁) * r⁻¹ ^ 3 + (2 * C₂) * r⁻¹ ^ 2
  refine ⟨(Cₛ / 2) * M₃, by positivity, Cₜ + Q * M₄, by dsimp [Q]; positivity, ?_⟩
  intro v t hLeft hRight z θ hz hZM
  rw [norm_integral_liftedBackwardChartIncrement_angle]
  have hv : 0 ≤ (v : ℝ) := NNReal.coe_nonneg v
  have hLeftTime : t - (v : ℝ) ∈ Icc 0 T := ⟨hLeft, (sub_le_self _ hv).trans hRight⟩
  have ht : t ∈ Icc 0 T := ⟨hv.trans (sub_nonneg.mp hLeft), hRight⟩
  have hz' : 0 < ‖z‖ := hε.trans_le hz
  let G := liftedBackwardChartIncrement ξ q T (t - (v : ℝ)) t z 0
  have hG : StronglyMeasurable G := (measurable_liftedBackwardChartIncrement _ _ _ _ _ _ _).stronglyMeasurable
  have hGbound (d : ℂ) : ‖G d‖ ≤ 2 * K := by
    exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (hGlobal t ht _ _) (hGlobal _ hLeftTime _ _))
  let p : ℝ × ℂ × ℂ := (t, z, 0)
  let df := fderiv ℝ F p
  let H := iteratedFDeriv ℝ 2 F p
  let x := chartSpaceDirection 1
  let y := chartSpaceDirection Complex.I
  let dt := df chartTimeDirection
  let dx := df x
  let dy := df y
  let dxx := secondDerivativeEntry H x x
  let dxy := secondDerivativeEntry H x y + secondDerivativeEntry H y x
  let dyy := secondDerivativeEntry H y y
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by simp [y]
  have hTb : ‖chartTimeDirection‖ = 1 := by norm_num [chartTimeDirection, Prod.norm_mk]
  have hHalf : ‖(0 : ℂ)‖ ≤ ‖z‖ / 2 := by
    rw [norm_zero]
    exact div_nonneg hz'.le (by norm_num)
  have hF₁ : ‖iteratedFDeriv ℝ 1 F p‖ ≤ C₁ := hFirst t ht z 0 hz hZM hHalf
  have hF₂ : ‖H‖ ≤ C₂ := hSecond t ht z 0 hz hZM hHalf
  have hDt : ‖dt‖ ≤ C₁ := (norm_fderiv_eval_le F p _ hTb).trans hF₁
  have hDx : ‖dx‖ ≤ C₁ := (norm_fderiv_eval_le F p _ hx).trans hF₁
  have hDy : ‖dy‖ ≤ C₁ := (norm_fderiv_eval_le F p _ hy).trans hF₁
  have hDxx : ‖dxx‖ ≤ C₂ := (norm_second_entry_le H _ _ hx hx).trans hF₂
  have hDyy : ‖dyy‖ ≤ C₂ := (norm_second_entry_le H _ _ hy hy).trans hF₂
  have hDxy : ‖dxy‖ ≤ C₂ + C₂ :=
    (norm_add_le _ _).trans (add_le_add ((norm_second_entry_le H _ _ hx hy).trans hF₂)
      ((norm_second_entry_le H _ _ hy hx).trans hF₂))
  have hPDE : dt + (1 / 2 : ℝ) • (dxx + dyy) = 0 := centeredChart_heat_derivative_entries hq.le hRight hz'
  have hNear (d : ℂ) (hd : ‖d‖ ≤ r) :
      ‖G d - backwardChartPolynomial (v : ℝ) dt dx dy dxx dxy dyy d‖ ≤
        Cₜ * (v : ℝ) ^ 2 + (Cₛ / 2) * ‖d‖ ^ 3 := by
    let ft (u : ℝ) := F (t - u * v, z, 0)
    let fx (u : ℝ) := F (t, z, u • d)
    have hs : ft 0 = fx 0 := by simp [ft, fx]
    have hT := hTime t (v : ℝ) v.2 hLeft hRight z hz hZM
    have hX := hSpace t ht z d hz hZM hd
    have hdt : iteratedDerivWithin 1 ft (Icc 0 1) 0 = -((v : ℝ) • dt) :=
      centeredChart_time_derivWithin hq.le hRight hz'
    have hdx : iteratedDerivWithin 1 fx (Icc 0 1) 0 = cartesianLinearPart dx dy d := by
      rw [show iteratedDerivWithin 1 fx (Icc 0 1) 0 = iteratedFDeriv ℝ 1 F p
        (fun _ => chartSpaceDirection d) from centeredChart_space_derivWithin hq.le hRight hz' d 1]
      rw [iteratedFDeriv_one_apply]
      exact linear_cartesian_direction df chartSpaceDirection d
    have hdxx : iteratedDerivWithin 2 fx (Icc 0 1) 0 = cartesianQuadraticPart dxx dxy dyy d := by
      rw [show iteratedDerivWithin 2 fx (Icc 0 1) 0 = H (fun _ => chartSpaceDirection d) from
        centeredChart_space_derivWithin hq.le hRight hz' d 2, ← secondDerivativeEntry_same]
      exact secondDerivativeEntry_cartesian_diagonal H chartSpaceDirection d
    have hXBound (u : ℝ) (hu : u ∈ Icc 0 1) :
        ‖iteratedDerivWithin 3 fx (Icc 0 1) u‖ ≤ 2 * ((Cₛ / 2) * ‖d‖ ^ 3) :=
      (hX.2 u hu).trans_eq (by ring)
    have hTaylor := norm_step_sub_right_endpoint_taylor_of_derivatives hs hT.1 hX.1
      hdt hdx hdxx hT.2 hXBound
    have hMoved : B (t, z + d, Complex.arg ((z + d) / z)) = F (t, z, d) := by
      have hd' : ‖d‖ < ‖z‖ := (hd.trans_lt (half_lt_self hε)).trans_le hz
      simpa [B, F] using liftedBackwardTest_eq_centeredLaplaceChart (θ := (0 : ℝ)) hd'
    have hStay : B (t - (v : ℝ), z, 0) = F (t - (v : ℝ), z, 0) := by
      have hn : z ≠ 0 := norm_pos_iff.1 hz'
      simpa [B, F, div_self hn] using liftedBackwardTest_eq_centeredLaplaceChart
        (ξ := ξ) (rate := q) (T := T) (s := t - (v : ℝ)) (θ := (0 : ℝ)) (d := (0 : ℂ)) (by simpa using hz')
    simp only [G, liftedBackwardChartIncrement, zero_add]
    change ‖(B (t, z + d, Complex.arg ((z + d) / z)) - B (t - (v : ℝ), z, 0)) -
      backwardChartPolynomial (v : ℝ) dt dx dy dxx dxy dyy d‖ ≤ _
    rw [hMoved, hStay]
    simpa [ft, fx, backwardChartPolynomial] using hTaylor
  have hQT : (‖dxx‖ + ‖dxy‖ + ‖dyy‖) / 2 ≤ 2 * C₂ := by linarith only [hDxx, hDxy, hDyy]
  have hLT : ‖dx‖ + ‖dy‖ ≤ 2 * C₁ := by linarith only [hDx, hDy]
  have hV : (v : ℝ) ≤ T := by linarith only [hLeft, hRight]
  have hResidual := norm_integral_backwardChartChange_le v hr hCₜ
    (div_nonneg hCₛ (by norm_num)) hK hV hG hGbound dt dx dy dxx dxy dyy hDt hLT hQT hPDE hNear
  have hPower : (Real.sqrt (v : ℝ)) ^ 4 = (v : ℝ) ^ 2 := by
    calc
      _ = ((Real.sqrt (v : ℝ)) ^ 2) ^ 2 := by ring
      _ = _ := congrArg (fun u : ℝ => u ^ 2) (Real.sq_sqrt hv)
  rw [hPower] at hResidual
  refine hResidual.trans_eq ?_
  dsimp [M₃, M₄, Q]
  ring

#print axioms centeredChart_heat_derivative_entries
#print axioms exists_liftedBackwardChartIncrement_gaussian_bound

end BrownianWinding

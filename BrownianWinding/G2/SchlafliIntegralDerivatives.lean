import BrownianWinding.G2.SchlafliSmallOrderNormalization
import BrownianWinding.G2.BesselSchlafliBoundary
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Positivity

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped Topology

noncomputable def expMomentIntegrand (A B : ℝ → ℝ) (m : ℕ) (u t : ℝ) : ℝ :=
  A t ^ m * Real.exp (u * A t) * B t

private theorem measurable_expMomentIntegrand {A B : ℝ → ℝ} (hA : Measurable A)
    (hB : Measurable B) (m : ℕ) (u : ℝ) : Measurable (expMomentIntegrand A B m u) := by
  unfold expMomentIntegrand
  fun_prop

private theorem hasDerivAt_expMoment {A B : ℝ → ℝ} (hA : Measurable A) (hB : Measurable B)
    {μ : Measure ℝ} {s : Set ℝ} {u : ℝ} (hu : s ∈ 𝓝 u) (m : ℕ)
    (hBase : Integrable (expMomentIntegrand A B m u) μ) {bound : ℝ → ℝ}
    (hBound : ∀ᵐ t ∂μ, ∀ v ∈ s, ‖expMomentIntegrand A B (m + 1) v t‖ ≤ bound t)
    (hInt : Integrable bound μ) :
    HasDerivAt (fun v => ∫ t, expMomentIntegrand A B m v t ∂μ)
      (∫ t, expMomentIntegrand A B (m + 1) u t ∂μ) u := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hu
    (Eventually.of_forall fun v => (measurable_expMomentIntegrand hA hB m v).aestronglyMeasurable) hBase
    ((measurable_expMomentIntegrand hA hB (m + 1) u).aestronglyMeasurable) hBound hInt ?_).2
  exact ae_of_all _ (fun t v _ => by
    have h := (((hasDerivAt_id v).mul_const (A t)).exp.const_mul (A t ^ m)).mul_const (B t)
    have hCoeff : A t ^ m * (Real.exp (id v * A t) * (1 * A t)) * B t =
        expMomentIntegrand A B (m + 1) v t := by
      simp only [expMomentIntegrand, id_eq, one_mul, pow_succ]
      ring
    simpa only [expMomentIntegrand, id_eq] using h.congr_deriv hCoeff)

noncomputable def circleIntegrand (ν : ℝ) : ℕ → ℝ → ℝ → ℝ :=
  expMomentIntegrand Real.cos (fun t => Real.cos (ν * t))

private theorem norm_circleIntegrand_le (ν : ℝ) (m : ℕ) (v t : ℝ) :
    ‖circleIntegrand ν m v t‖ ≤ Real.exp |v| := by
  rw [circleIntegrand, expMomentIntegrand, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_pos (Real.exp_pos _)]
  have hA : |Real.cos t| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one t)
  have hExp : Real.exp (v * Real.cos t) ≤ Real.exp |v| := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |v * Real.cos t| := le_abs_self _
      _ ≤ |v| := by
        rw [abs_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg v)
  calc
    _ ≤ (1 * Real.exp |v|) * 1 := by
      exact mul_le_mul (mul_le_mul hA hExp (Real.exp_pos _).le zero_le_one)
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Differentiating the circular integral inserts one additional cosine. -/
private theorem hasDerivAt_schlafliCircleMoment (ν : ℝ) (m : ℕ) (u : ℝ) :
    HasDerivAt (fun v => ∫ t in 0..Real.pi, circleIntegrand ν m v t)
      (∫ t in 0..Real.pi, circleIntegrand ν (m + 1) u t) u := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 Real.pi)
  letI : IsFiniteMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioc]
  have hCos : Measurable (fun t : ℝ => Real.cos (ν * t)) := by fun_prop
  have hBase : Integrable (circleIntegrand ν m u) μ := by
    refine (integrable_const (Real.exp |u|)).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (measurable_expMomentIntegrand Real.continuous_cos.measurable hCos m u).aestronglyMeasurable
    · simpa only [abs_of_pos (Real.exp_pos _), Real.norm_eq_abs] using norm_circleIntegrand_le ν m u t
  have hDom : ∀ᵐ t ∂μ, ∀ v ∈ Ioo (u - 1) (u + 1),
      ‖circleIntegrand ν (m + 1) v t‖ ≤ Real.exp (|u| + 1) := by
    exact ae_of_all _ fun t v hv => (norm_circleIntegrand_le ν (m + 1) v t).trans <|
      Real.exp_le_exp.mpr (by
        obtain ⟨hv₁, hv₂⟩ := hv
        have hu₁ := neg_abs_le u
        have hu₂ := le_abs_self u
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le]
  exact hasDerivAt_expMoment Real.continuous_cos.measurable hCos
    (Ioo_mem_nhds (by linarith) (by linarith)) m hBase hDom (integrable_const (Real.exp (|u| + 1)))

noncomputable def rayIntegrand (ν : ℝ) : ℕ → ℝ → ℝ → ℝ :=
  expMomentIntegrand (fun t => -Real.cosh t) (fun t => Real.exp (-ν * t))

private theorem pow_mul_exp_neg_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (m : ℕ) :
    b ^ m * Real.exp (-a * b) ≤ (m.factorial : ℝ) / a ^ m := by
  have hFact : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h := Real.pow_div_factorial_le_exp (a * b) (mul_nonneg ha.le hb) m
  rw [mul_pow, div_le_iff₀ hFact] at h
  apply (le_div_iff₀ (pow_pos ha m)).2
  calc
    _ = (a ^ m * b ^ m) * Real.exp (-a * b) := by ring
    _ ≤ (Real.exp (a * b) * (m.factorial : ℝ)) * Real.exp (-a * b) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_right_comm, ← Real.exp_add]; simp [neg_mul]

private theorem norm_rayIntegrand_le (ν : ℝ) (m : ℕ) {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) (t : ℝ) :
    ‖rayIntegrand ν m u t‖ ≤ ((m.factorial : ℝ) / a ^ m) * Real.exp (-ν * t) := by
  have hC : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
  rw [rayIntegrand, expMomentIntegrand, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg hC, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_neg]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply le_trans _ (pow_mul_exp_neg_le ha hC m)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hau hC)

private theorem integrableOn_rayIntegrand {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) (m : ℕ) :
    IntegrableOn (rayIntegrand ν m u) (Ioi 0) := by
  have hA : Measurable (fun t : ℝ => -Real.cosh t) := by fun_prop
  have hB : Measurable (fun t : ℝ => Real.exp (-ν * t)) := by fun_prop
  exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).const_mul ((m.factorial : ℝ) / u ^ m)).mono'
    (measurable_expMomentIntegrand hA hB m u).aestronglyMeasurable
    (ae_of_all _ (norm_rayIntegrand_le ν m hu le_rfl))

/-- Differentiating the ray inserts one factor of `-cosh t`. -/
private theorem hasDerivAt_schlafliRayMoment {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) (m : ℕ) :
    HasDerivAt (fun v => ∫ t in Ioi (0 : ℝ), rayIntegrand ν m v t)
      (∫ t in Ioi (0 : ℝ), rayIntegrand ν (m + 1) u t) u := by
  have hA : Measurable (fun t : ℝ => -Real.cosh t) := by fun_prop
  have hB : Measurable (fun t : ℝ => Real.exp (-ν * t)) := by fun_prop
  have ha : 0 < u / 2 := by positivity
  have hDom : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), ∀ v ∈ Ioi (u / 2),
      ‖rayIntegrand ν (m + 1) v t‖ ≤ (((m + 1).factorial : ℝ) / (u / 2) ^ (m + 1)) * Real.exp (-ν * t) :=
    ae_of_all _ fun t v hv => norm_rayIntegrand_le ν (m + 1) ha hv.le t
  exact hasDerivAt_expMoment hA hB (Ioi_mem_nhds (by linarith)) m (integrableOn_rayIntegrand hν hu m)
    hDom ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).const_mul _)

/-- The zeroth circular moment is the original circular term. -/
private theorem schlafliCircleMoment_zero (ν u : ℝ) :
    (∫ t in 0..Real.pi, circleIntegrand ν 0 u t) = schlafliCircle ν u := by
  simp only [circleIntegrand, expMomentIntegrand, pow_zero, one_mul, schlafliCircle]

/-- The zeroth hyperbolic moment is the original hyperbolic ray. -/
private theorem schlafliRayMoment_zero (ν u : ℝ) :
    (∫ t in Ioi (0 : ℝ), rayIntegrand ν 0 u t) = schlafliRay ν u := by
  simp only [rayIntegrand, expMomentIntegrand, pow_zero, one_mul, schlafliRay, mul_neg,
    neg_mul, sub_eq_add_neg, Real.exp_add]

private theorem circle_order_raise (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ t in 0..Real.pi, circleIntegrand ν 1 u t) - ν / u * schlafliCircle ν u -
      schlafliCircle (ν + 1) u = -(Real.sin (Real.pi * ν) * Real.exp (-u)) / u := by
  let G (t : ℝ) := Real.exp (u * Real.cos t) * Real.sin (ν * t)
  let G₁ (t : ℝ) := Real.exp (u * Real.cos t) *
    (-u * Real.sin t * Real.sin (ν * t) + ν * Real.cos (ν * t))
  have hDeriv (t : ℝ) : HasDerivAt G (G₁ t) t := by
    have hS := (Real.hasDerivAt_sin (ν * t)).comp t ((hasDerivAt_id t).const_mul ν)
    have hE := ((Real.hasDerivAt_cos t).const_mul u).exp
    convert hE.mul hS using 1 <;> first | rfl | (simp only [G₁, id_eq, Function.comp_apply, mul_one]; ring)
  have hCont : Continuous G₁ := by unfold G₁; fun_prop
  have hTot : (∫ t in 0..Real.pi, G₁ t) = Real.sin (Real.pi * ν) * Real.exp (-u) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t) (hCont.intervalIntegrable _ _)]
    simp [G, mul_comm ν Real.pi, mul_comm (Real.exp (-u))]
  have hc (w : ℝ) : Continuous (fun t : ℝ => Real.exp (u * Real.cos t) * Real.cos (w * t)) := by fun_prop
  have hOne : Continuous (circleIntegrand ν 1 u) := by unfold circleIntegrand expMomentIntegrand; fun_prop
  unfold schlafliCircle
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hOne.intervalIntegrable _ _) ((hc ν).intervalIntegrable _ _ |>.const_mul _),
    ← intervalIntegral.integral_sub ((hOne.intervalIntegrable _ _).sub ((hc ν).intervalIntegrable _ _ |>.const_mul _))
      ((hc (ν + 1)).intervalIntegrable _ _)]
  calc
    _ = ∫ t in 0..Real.pi, (-u⁻¹) * G₁ t := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [circleIntegrand, expMomentIntegrand, pow_one, add_mul, one_mul, Real.cos_add, G₁]
      field_simp [hu.ne']
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, hTot]; ring

private theorem ray_order_raise {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), rayIntegrand ν 1 u t) - ν / u * schlafliRay ν u +
      schlafliRay (ν + 1) u = -Real.exp (-u) / u := by
  let G (t : ℝ) := Real.exp (-u * Real.cosh t - ν * t)
  let G₁ (t : ℝ) := (-u * Real.sinh t - ν) * G t
  have hDeriv (t : ℝ) : HasDerivAt G (G₁ t) t := by
    convert ((((Real.hasDerivAt_cosh t).const_mul (-u)).sub ((hasDerivAt_id t).const_mul ν))).exp using 1 <;>
      first | rfl | (simp only [G₁, G, Pi.sub_apply, id_eq, mul_one]; ring)
  have hZero (w t : ℝ) : rayIntegrand w 0 u t = Real.exp (-u * Real.cosh t - w * t) := by
    simp only [rayIntegrand, expMomentIntegrand, pow_zero, one_mul, mul_neg,
      neg_mul, sub_eq_add_neg, Real.exp_add]
  have hI0 : IntegrableOn G (Ioi 0) := by
    exact (integrableOn_rayIntegrand hν hu 0).congr_fun (fun t _ => hZero ν t) measurableSet_Ioi
  have hI1 := integrableOn_rayIntegrand hν hu 1
  have hIp : IntegrableOn (fun t : ℝ => Real.exp (-u * Real.cosh t - (ν + 1) * t)) (Ioi 0) := by
    exact (integrableOn_rayIntegrand (by positivity : 0 < ν + 1) hu 0).congr_fun
      (fun t _ => hZero (ν + 1) t) measurableSet_Ioi
  let F (t : ℝ) := rayIntegrand ν 1 u t - (ν / u) * G t + Real.exp (-u * Real.cosh t - (ν + 1) * t)
  have hF : IntegrableOn F (Ioi 0) := (hI1.sub (hI0.const_mul (ν / u))).add hIp
  have hPoint (t : ℝ) : F t = u⁻¹ * G₁ t := by
    have hDiff : Real.exp (-u * Real.cosh t - (ν + 1) * t) =
        (Real.cosh t - Real.sinh t) * G t := by
      change _ = (Real.cosh t - Real.sinh t) * Real.exp (-u * Real.cosh t - ν * t)
      rw [Real.cosh_sub_sinh, ← Real.exp_add]
      congr 1
      ring
    have hOne : rayIntegrand ν 1 u t = -Real.cosh t * G t := by
      simp only [rayIntegrand, expMomentIntegrand, pow_one, G, mul_neg, neg_mul,
        sub_eq_add_neg, Real.exp_add, mul_assoc]
    dsimp only [F]
    rw [hDiff, hOne]
    change -Real.cosh t * G t - (ν / u) * G t + (Real.cosh t - Real.sinh t) * G t = _
    dsimp [G₁]
    field_simp [hu.ne']
    ring
  have hIG : IntegrableOn G₁ (Ioi 0) := by
    have hScale : IntegrableOn (fun t => u * F t) (Ioi 0) := hF.const_mul u
    apply hScale.congr_fun _ measurableSet_Ioi
    intro t _
    change u * F t = G₁ t
    rw [hPoint, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  have hLim : Tendsto G atTop (𝓝 0) := by
    have hD : Tendsto (fun t : ℝ => Real.exp (-ν * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hν)).2 tendsto_id)
    apply squeeze_zero (fun t => (Real.exp_pos _).le) _ hD
    intro t
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg hu.le (Real.cosh_pos t).le]
  have hTot := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hDeriv t) hIG hLim
  have hTot' : (∫ t in Ioi (0 : ℝ), G₁ t) = -Real.exp (-u) := by
    simpa [G] using hTot
  unfold schlafliRay
  rw [← integral_const_mul, ← integral_sub hI1 (hI0.const_mul (ν / u))]
  have hAdd := integral_add (hI1.sub (hI0.const_mul (ν / u))) hIp
  simp only [Pi.sub_apply] at hAdd
  rw [← hAdd]
  change (∫ t in Ioi (0 : ℝ), F t) = _
  simp_rw [hPoint, integral_const_mul, hTot']
  ring

/-- Schläfli's circular and hyperbolic endpoint contributions cancel in the
first-kind order-raising derivative identity. -/
theorem hasDerivAt_schlafliI_raise {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) :
    HasDerivAt (schlafliI ν) (ν / u * schlafliI ν u + schlafliI (ν + 1) u) u := by
  have hC := hasDerivAt_schlafliCircleMoment ν 0 u
  have hR := hasDerivAt_schlafliRayMoment hν hu 0
  simp_rw [schlafliCircleMoment_zero] at hC
  simp_rw [schlafliRayMoment_zero] at hR
  have h := (hC.div_const Real.pi).sub (hR.const_mul (Real.sin (Real.pi * ν) / Real.pi))
  apply h.congr_deriv
  have hShift : Real.sin (Real.pi * (ν + 1)) = -Real.sin (Real.pi * ν) := by
    rw [mul_add, mul_one, Real.sin_add, Real.sin_pi, Real.cos_pi]
    ring
  rw [schlafliI, schlafliI, hShift]
  linear_combination (circle_order_raise ν hu) / Real.pi -
    (Real.sin (Real.pi * ν) / Real.pi) * ray_order_raise hν hu

noncomputable def schlafliMoment (ν : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  (∫ t in 0..Real.pi, circleIntegrand ν m u t) / Real.pi -
    Real.sin (Real.pi * ν) / Real.pi * (∫ t in Ioi (0 : ℝ), rayIntegrand ν m u t)

private theorem hasDerivAt_schlafliMoment {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) (m : ℕ) :
    HasDerivAt (schlafliMoment ν m) (schlafliMoment ν (m + 1) u) u :=
  ((hasDerivAt_schlafliCircleMoment ν m u).div_const Real.pi).sub
    ((hasDerivAt_schlafliRayMoment hν hu m).const_mul (Real.sin (Real.pi * ν) / Real.pi))

/-- First derivative of the full Schläfli expression. -/
noncomputable def schlafliIDeriv (ν u : ℝ) : ℝ := schlafliMoment ν 1 u

/-- Second derivative of the full Schläfli expression. -/
noncomputable def schlafliIDeriv₂ (ν u : ℝ) : ℝ := schlafliMoment ν 2 u

theorem hasDerivAt_schlafliI {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) :
    HasDerivAt (schlafliI ν) (schlafliIDeriv ν u) u := by
  have hForm : schlafliMoment ν 0 = schlafliI ν := by
    funext v
    simp only [schlafliMoment, schlafliI, schlafliCircleMoment_zero, schlafliRayMoment_zero]
  rw [← hForm, schlafliIDeriv]
  exact hasDerivAt_schlafliMoment hν hu 0

theorem hasDerivAt_schlafliIDeriv {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) :
    HasDerivAt (schlafliIDeriv ν) (schlafliIDeriv₂ ν u) u := hasDerivAt_schlafliMoment hν hu 1

private theorem circleMoment_operator (ν u : ℝ) :
    u ^ 2 * (∫ t in 0..Real.pi, circleIntegrand ν 2 u t) +
      u * (∫ t in 0..Real.pi, circleIntegrand ν 1 u t) -
        (u ^ 2 + ν ^ 2) * (∫ t in 0..Real.pi, circleIntegrand ν 0 u t) =
      -(ν * Real.sin (Real.pi * ν) * Real.exp (-u)) := by
  have hInt (m : ℕ) : IntervalIntegrable (circleIntegrand ν m u) volume 0 Real.pi :=
    (show Continuous (circleIntegrand ν m u) by unfold circleIntegrand expMomentIntegrand; fun_prop).intervalIntegrable _ _
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add ((hInt 2).const_mul _) ((hInt 1).const_mul _),
    ← intervalIntegral.integral_sub (((hInt 2).const_mul _).add ((hInt 1).const_mul _)) ((hInt 0).const_mul _)]
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans (integral_schlafliCircle_operator u ν)
  simp only [circleIntegrand, expMomentIntegrand, pow_zero, one_mul, pow_one]
  ring

private theorem rayMoment_operator {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) :
    u ^ 2 * (∫ t in Ioi (0 : ℝ), rayIntegrand ν 2 u t) +
      u * (∫ t in Ioi (0 : ℝ), rayIntegrand ν 1 u t) -
        (u ^ 2 + ν ^ 2) * (∫ t in Ioi (0 : ℝ), rayIntegrand ν 0 u t) =
      -ν * Real.exp (-u) := by
  have hInt := integrableOn_rayIntegrand hν hu
  simp_rw [← integral_const_mul]
  rw [← integral_add ((hInt 2).const_mul _) ((hInt 1).const_mul _)]
  have hSub := integral_sub (((hInt 2).const_mul (u ^ 2)).add ((hInt 1).const_mul u))
    ((hInt 0).const_mul (u ^ 2 + ν ^ 2))
  simp only [Pi.add_apply] at hSub
  rw [← hSub]
  refine (integral_congr_ae <| ae_of_all _ fun t => ?_).trans (integral_schlafliRay_operator hu hν)
  simp only [rayIntegrand, expMomentIntegrand, pow_zero, one_mul, pow_one, mul_neg, neg_mul,
    sub_eq_add_neg (-(u * Real.cosh t)) (ν * t), Real.exp_add]
  ring

/-- The circle and ray boundary operators give one homogeneous Bessel equation. -/
theorem schlafliI_differentialEquation {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) :
    u ^ 2 * schlafliIDeriv₂ ν u + u * schlafliIDeriv ν u = (u ^ 2 + ν ^ 2) * schlafliI ν u := by
  have hI : schlafliI ν u = schlafliMoment ν 0 u := by
    simp only [schlafliMoment, schlafliI, schlafliCircleMoment_zero, schlafliRayMoment_zero]
  rw [hI, schlafliIDeriv, schlafliIDeriv₂]
  unfold schlafliMoment
  linear_combination (circleMoment_operator ν u) / Real.pi -
    (Real.sin (Real.pi * ν) / Real.pi) * rayMoment_operator hν hu

private theorem tendsto_radius_mul_circleMoment : ∀ ν : ℝ,
    Tendsto (fun u : ℝ => u * ∫ t in 0..Real.pi, circleIntegrand ν 1 u t) (𝓝[>] 0) (𝓝 0) := by
  intro ν
  let μ := (volume : Measure ℝ).restrict (Ioc 0 Real.pi)
  letI : IsFiniteMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioc]
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_const_mul]
  suffices h : Tendsto (fun u : ℝ => ∫ t, u * circleIntegrand ν 1 u t ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) by simpa only [integral_zero] using h
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp 1)
  · exact Eventually.of_forall fun u =>
      (show Continuous (fun t : ℝ => u * circleIntegrand ν 1 u t) by unfold circleIntegrand expMomentIntegrand; fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with u (hu : 0 < u) (hu' : u < 1)
    exact ae_of_all _ fun t => by
      rw [norm_mul, Real.norm_eq_abs u, abs_of_pos hu]
      refine (mul_le_mul_of_nonneg_left (norm_circleIntegrand_le ν 1 u t) hu.le).trans ?_
      rw [abs_of_pos hu]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le hu'.le).trans (Real.exp_le_exp.mpr hu'.le)
  · exact integrable_const _
  · exact ae_of_all _ fun t => by
      have hC : ContinuousAt (fun u : ℝ => u * circleIntegrand ν 1 u t) 0 := by
        unfold circleIntegrand expMomentIntegrand
        fun_prop
      simpa only [zero_mul] using hC.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private theorem tendsto_radius_mul_rayMoment {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun u : ℝ => u * ∫ t in Ioi (0 : ℝ), rayIntegrand ν 1 u t) (𝓝[>] 0) (𝓝 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  simp_rw [← integral_const_mul]
  suffices h : Tendsto (fun u : ℝ => ∫ t, u * rayIntegrand ν 1 u t ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) by simpa only [integral_zero] using h
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => Real.exp (-ν * t))
  · exact Eventually.of_forall fun u =>
      (show Continuous (fun t : ℝ => u * rayIntegrand ν 1 u t) by unfold rayIntegrand expMomentIntegrand; fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact ae_of_all _ fun t => by
      rw [norm_mul, Real.norm_eq_abs u, abs_of_pos hu]
      refine (mul_le_mul_of_nonneg_left (norm_rayIntegrand_le ν 1 hu le_rfl t) hu.le).trans_eq ?_
      simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_div, ← mul_assoc,
        mul_inv_cancel₀ hu.ne', one_mul]
  · exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0
  · exact ae_of_all _ fun t => by
      have hC : ContinuousAt (fun u : ℝ => u * rayIntegrand ν 1 u t) 0 := by
        unfold rayIntegrand expMomentIntegrand
        fun_prop
      simpa only [zero_mul] using hC.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

/-- The Schläfli derivative multiplied by its argument vanishes at zero. -/
theorem tendsto_radius_mul_schlafliIDeriv {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun u : ℝ => u * schlafliIDeriv ν u) (𝓝[>] 0) (𝓝 0) := by
  have hC := (tendsto_radius_mul_circleMoment ν).div_const Real.pi
  have hR := (tendsto_radius_mul_rayMoment hν).const_mul (Real.sin (Real.pi * ν) / Real.pi)
  have h := hC.sub hR
  simp only [zero_div, mul_zero, sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun u => by unfold schlafliIDeriv schlafliMoment; ring

#print axioms hasDerivAt_schlafliCircleMoment
#print axioms hasDerivAt_schlafliRayMoment
#print axioms hasDerivAt_schlafliI_raise
#print axioms schlafliI_differentialEquation
#print axioms tendsto_radius_mul_schlafliIDeriv

end BrownianWinding

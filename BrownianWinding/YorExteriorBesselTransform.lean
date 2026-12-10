import BrownianWinding.G2.LiftedDensityAnalytic
import BrownianWinding.G2.YorKernel
import BrownianWinding.YorAbelEvenTransform
import BrownianWinding.YorAbelRayTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped Topology

/-- The exterior cosine transform of the lifted Bessel kernel. The premise is
the scalar Schläfli formula at Lebesgue almost every positive order. -/
theorem integral_besselIFirst_cos_eq_yorPhi_difference {u θ : ℝ}
    (hu : 0 < u) (hθ : Real.pi < |θ|)
    (hSchlafli : ∀ᵐ ν : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      besselIFirst ν u = (1 / Real.pi) *
        (∫ t in Icc (0 : ℝ) Real.pi, Real.exp (u * Real.cos t) * Real.cos (ν * t)) -
        (Real.sin (Real.pi * ν) / Real.pi) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t - ν * t))) :
    (∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * besselIFirst ν u) =
      (1 / 2 : ℝ) * (External.yorPhi u (θ - Real.pi) - External.yorPhi u (θ + Real.pi)) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let F (ν : ℝ) := Real.cos (ν * θ) * besselIFirst ν u
  let A (n : ℕ) := ∫ ν, Real.exp (-ε n * ν) * F ν ∂μ
  let C (n : ℕ) := ∫ t in Icc (0 : ℝ) Real.pi, abelCircleIntegrand u θ (ε n) t
  let R (e : ℝ) := ∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * abelRayResolvent θ e t
  have hF : Integrable F μ := by
    have hB : Integrable (fun ν => besselIFirst ν u) μ :=
      (integrableOn_besselIFirst_order hu).mono_set Ioi_subset_Ici_self
    have hCos : Continuous (fun ν : ℝ => Real.cos (ν * θ)) := by fun_prop
    refine hB.mono' (hCos.aestronglyMeasurable.mul hB.aestronglyMeasurable) ?_
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine ae_of_all _ fun ν hν => ?_
    have hNonneg := besselIFirst_nonnegative (le_of_lt hν) hu.le
    change ‖Real.cos (ν * θ) * besselIFirst ν u‖ ≤ besselIFirst ν u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hNonneg]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hNonneg
  have hDamped (n : ℕ) : A n = (1 / (2 * Real.pi)) * (C n - R (ε n)) := by
    have he : 0 < ε n := by dsimp [ε]; positivity
    obtain ⟨hCI, hC⟩ := integral_schlafliCircle_with_abel_damping hu he θ
    obtain ⟨hRI, hR⟩ := integral_schlafliRay_with_abel_damping hu he θ
    let Fc (ν : ℝ) := Real.exp (-ε n * ν) * Real.cos (θ * ν) *
      (∫ t in Icc (0 : ℝ) Real.pi, Real.exp (u * Real.cos t) * Real.cos (ν * t))
    let Fr (ν : ℝ) := Real.exp (-ε n * ν) * Real.sin (Real.pi * ν) * Real.cos (θ * ν) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t - ν * t))
    calc
      _ = ∫ ν, (1 / Real.pi) * (Fc ν - Fr ν) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hSchlafli] with ν hν
        dsimp [F, Fc, Fr]
        rw [hν, mul_comm ν θ]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_sub (show Integrable Fc μ from hCI)
          (show Integrable Fr μ from hRI)]
        change (1 / Real.pi) * ((∫ ν, Fc ν ∂μ) - ∫ ν, Fr ν ∂μ) = _
        rw [show (∫ ν, Fc ν ∂μ) = (1 / 2 : ℝ) * C n from hC,
          show (∫ ν, Fr ν ∂μ) = (1 / 2 : ℝ) * R (ε n) from hR]
        field_simp [Real.pi_ne_zero] <;> ring
  have hFirst : Tendsto A atTop (𝓝 (∫ ν, F ν ∂μ)) :=
    tendsto_integral_abel_undamped hF
  have hCircle : Tendsto C atTop (𝓝 0) := tendsto_integral_abelCircle_zero u θ hθ
  have hRay : Tendsto (fun n => R (ε n)) atTop (𝓝 (R 0)) := tendsto_integral_abelRay_undamped hu hθ
  have hSecond : Tendsto A atTop (𝓝 ((1 / (2 * Real.pi)) * (0 - R 0))) := by
    exact ((hCircle.sub hRay).const_mul (1 / (2 * Real.pi))).congr'
      (Filter.Eventually.of_forall fun n => (hDamped n).symm)
  rw [show (∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * besselIFirst ν u) = ∫ ν, F ν ∂μ by rfl,
    tendsto_nhds_unique hFirst hSecond]
  unfold External.yorPhi
  have hPos (a : ℝ) (ha : a ≠ 0) : IntegrableOn
      (fun s : ℝ => Real.exp (-u * Real.cosh s) * (a / (s ^ 2 + a ^ 2))) (Ioi 0) := by
    have hBase := integrableOn_negative_cosh_exp hu
    apply (hBase.mul_const |a|⁻¹).mono' (by fun_prop)
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
      abs_of_nonneg (show 0 ≤ s ^ 2 + a ^ 2 by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    calc
      _ ≤ |a| / a ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero ha)
        (le_add_of_nonneg_left (sq_nonneg _))
      _ = _ := by rw [← sq_abs a]; field_simp [abs_ne_zero.mpr ha]
  have hMinus : θ - Real.pi ≠ 0 := by
    intro he
    have : θ = Real.pi := sub_eq_zero.mp he
    rw [this, abs_of_pos Real.pi_pos] at hθ
    exact lt_irrefl _ hθ
  have hPlus : θ + Real.pi ≠ 0 := by
    intro he
    have : θ = -Real.pi := by linarith only [he]
    rw [this, abs_neg, abs_of_pos Real.pi_pos] at hθ
    exact lt_irrefl _ hθ
  let J (a : ℝ) := ∫ s, Real.exp (-u * Real.cosh s) * (a / (s ^ 2 + a ^ 2)) ∂μ
  have hResolve : R 0 = J (θ + Real.pi) - J (θ - Real.pi) := by
    unfold J
    rw [← integral_sub (hPos _ hPlus) (hPos _ hMinus)]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    dsimp [R, abelRayResolvent]
    rw [zero_add, show Real.pi - θ = -(θ - Real.pi) by ring, add_comm Real.pi θ, neg_sq, neg_div,
      add_comm ((θ - Real.pi) ^ 2), add_comm ((θ + Real.pi) ^ 2)]
    ring
  rw [hResolve]
  change _ = (1 / 2 : ℝ) * ((1 / Real.pi) * J (θ - Real.pi) - (1 / Real.pi) * J (θ + Real.pi))
  have hFactor : (1 : ℝ) / (2 * Real.pi) = (1 / 2) * (1 / Real.pi) := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hFactor]
  ring

end BrownianWinding

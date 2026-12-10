import BrownianWinding.G2.YorKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped Topology

private theorem positive_resolvent_scale {a : ℝ} (ha : 0 < a) (s : ℝ) :
    a / (s ^ 2 + a ^ 2) = a⁻¹ * (1 + (a⁻¹ * s) ^ 2)⁻¹ := by
  have h₁ : s ^ 2 + a ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ha.ne')).ne'
  have h₂ : 1 + (a⁻¹ * s) ^ 2 ≠ 0 := by positivity
  field_simp [ha.ne', h₁, h₂] <;> ring

private theorem integrable_positive_resolvent {a : ℝ} (ha : 0 < a) :
    Integrable (fun s : ℝ => a / (s ^ 2 + a ^ 2)) := by
  simp_rw [positive_resolvent_scale ha]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero ha.ne')).const_mul a⁻¹

/-- The analytic Yor expression is continuous away from its zero-argument
resolvent and the zero-radial-parameter boundary. -/
theorem continuousAt_yorPhi {u a : ℝ} (hu : 0 < u) (ha : a ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => External.yorPhi p.1 p.2) (u, a) := by
  let δ : ℝ := |a| / 2
  let F (p : ℝ × ℝ) (s : ℝ) : ℝ :=
    Real.exp (-p.1 * Real.cosh s) * (p.2 / (s ^ 2 + p.2 ^ 2))
  let M (s : ℝ) : ℝ := 4 * (δ / (s ^ 2 + δ ^ 2))
  have hδ : 0 < δ := by exact div_pos (abs_pos.mpr ha) (by norm_num)
  have hDom : Integrable M (volume.restrict (Ioi (0 : ℝ))) :=
    ((integrable_positive_resolvent hδ).const_mul 4).integrableOn
  unfold External.yorPhi
  apply continuousAt_const.mul
  change Tendsto (fun p => ∫ s in Ioi (0 : ℝ), F p s) (𝓝 (u, a))
    (𝓝 (∫ s in Ioi (0 : ℝ), F (u, a) s))
  refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hDom ?_
  · apply Eventually.of_forall
    intro p
    unfold F
    fun_prop
  · have hu' : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, a), 0 < p.1 :=
      continuous_fst.continuousAt.eventually (Ioi_mem_nhds hu)
    have habs : δ < |a| ∧ |a| < 4 * δ := by
      have hap := abs_pos.mpr ha
      dsimp [δ]
      constructor <;> linarith
    have ha' : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, a), δ < |p.2| ∧ |p.2| < 4 * δ :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually (Ioo_mem_nhds habs.1 habs.2)
    filter_upwards [hu', ha'] with p hp hpδ
    exact ae_of_all _ fun s => by
      have hD₀ : 0 < s ^ 2 + δ ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hδ.ne')
      have hD' : s ^ 2 + δ ^ 2 ≤ s ^ 2 + p.2 ^ 2 := by
        rw [← sq_abs p.2]
        gcongr <;> exact hpδ.1.le
      have hD := hD₀.trans_le hD'
      have hE : Real.exp (-p.1 * Real.cosh s) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le)
          (Real.cosh_pos _).le)
      unfold F M
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
        abs_of_pos hD]
      calc
        _ ≤ 1 * (|p.2| / (s ^ 2 + p.2 ^ 2)) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
        _ = |p.2| / (s ^ 2 + p.2 ^ 2) := one_mul _
        _ ≤ |p.2| / (s ^ 2 + δ ^ 2) := div_le_div_of_nonneg_left (abs_nonneg _) hD₀ hD'
        _ ≤ _ := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hpδ.2.le hD₀.le
  · exact ae_of_all _ fun s => by
      have hDen : s ^ 2 + a ^ 2 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ha)).ne'
      have hQ : ContinuousAt (fun p : ℝ × ℝ => p.2 / (s ^ 2 + p.2 ^ 2)) (u, a) :=
        continuous_snd.continuousAt.div (by fun_prop) hDen
      have hE : ContinuousAt (fun p : ℝ × ℝ => Real.exp (-p.1 * Real.cosh s)) (u, a) := by
        fun_prop
      exact (hE.mul hQ).tendsto

/-- A nonzero winding index off the chord lies strictly outside the principal strip. -/
theorem pi_lt_abs_noncentral_angle {x z y : ℂ} (hy : y ∉ segment ℝ x z)
    {k : ℤ} (hk : k ≠ 0) :
    Real.pi < |2 * Real.pi * (k : ℝ) + bridgePhi x z y| := by
  have hφ := bridgePhi_mem_Ioo hy
  have hp : 0 ≤ 2 * Real.pi := by positivity
  rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with hNeg | hPos
  · have hCast : (k : ℝ) ≤ -1 := by exact_mod_cast hNeg
    have hBound := mul_le_mul_of_nonneg_left hCast hp
    have hθ : 2 * Real.pi * (k : ℝ) + bridgePhi x z y < -Real.pi :=
      by linarith [hφ.2]
    rw [abs_of_neg (hθ.trans (neg_lt_zero.mpr Real.pi_pos))]
    linarith
  · have hCast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hPos
    have hBound := mul_le_mul_of_nonneg_left hCast hp
    have hθ : Real.pi < 2 * Real.pi * (k : ℝ) + bridgePhi x z y :=
      by linarith [hφ.1]
    rwa [abs_of_pos (Real.pi_pos.trans hθ)]

/-- Continuity of the explicit Yor atom as a function of the terminal endpoint. -/
theorem continuousAt_yorBridgeExpression {h : ℝ} {x z y : ℂ} {k : ℤ}
    (hh : 0 < h) (hy : y ∉ segment ℝ x z) (hk : k ≠ 0) :
    ContinuousAt (fun q : ℂ =>
      let u := bridgeU h x q y
      let φ := bridgePhi x q y
      let θ := 2 * Real.pi * (k : ℝ) + φ
      Real.exp (-u * Real.cos φ) * (External.yorPhi u (θ - Real.pi) -
        External.yorPhi u (θ + Real.pi))) z := by
  let U (q : ℂ) := bridgeU h x q y
  let Φ (q : ℂ) := bridgePhi x q y
  let Θ (q : ℂ) := 2 * Real.pi * (k : ℝ) + Φ q
  have hU : ContinuousAt U z := by unfold U bridgeU; fun_prop
  have hx : x - y ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    exact hy (left_mem_segment ℝ x z)
  have hz : z - y ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    exact hy (right_mem_segment ℝ x z)
  have hSlit : (z - y) / (x - y) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨(bridgePhi_mem_Ioo hy).2.ne, div_ne_zero hz hx⟩
  have hRatio : ContinuousAt (fun q : ℂ => (q - y) / (x - y)) z := by fun_prop
  have hArg : ContinuousAt Complex.arg ((z - y) / (x - y)) := Complex.continuousAt_arg hSlit
  have hΦ : ContinuousAt Φ z := by
    simpa only [Φ, bridgePhi, Function.comp_def] using hArg.comp_of_eq hRatio rfl
  have hΘ : ContinuousAt Θ z := continuousAt_const.add hΦ
  have hExt : Real.pi < |Θ z| := pi_lt_abs_noncentral_angle hy hk
  have hMinus : Θ z - Real.pi ≠ 0 := by
    intro hq
    simpa [sub_eq_zero.mp hq, abs_of_pos Real.pi_pos] using hExt
  have hPlus : Θ z + Real.pi ≠ 0 := by
    intro hq
    have hq' : Θ z = -Real.pi := by linarith
    simpa [hq', abs_of_pos Real.pi_pos] using hExt
  have hMinusPair : ContinuousAt (fun q : ℂ => (U q, Θ q - Real.pi)) z :=
    hU.prodMk (hΘ.sub continuousAt_const)
  have hPlusPair : ContinuousAt (fun q : ℂ => (U q, Θ q + Real.pi)) z :=
    hU.prodMk (hΘ.add continuousAt_const)
  have hMinusPhi : ContinuousAt (fun p : ℝ × ℝ => External.yorPhi p.1 p.2) (U z, Θ z - Real.pi) :=
    continuousAt_yorPhi (bridgeU_pos hh hy) hMinus
  have hPlusPhi : ContinuousAt (fun p : ℝ × ℝ => External.yorPhi p.1 p.2) (U z, Θ z + Real.pi) :=
    continuousAt_yorPhi (bridgeU_pos hh hy) hPlus
  have hm : ContinuousAt (fun q : ℂ => External.yorPhi (U q) (Θ q - Real.pi)) z := by
    simpa only [Function.comp_def] using hMinusPhi.comp_of_eq hMinusPair rfl
  have hp : ContinuousAt (fun q : ℂ => External.yorPhi (U q) (Θ q + Real.pi)) z := by
    simpa only [Function.comp_def] using hPlusPhi.comp_of_eq hPlusPair rfl
  have hE : ContinuousAt (fun q : ℂ => Real.exp (-U q * Real.cos (Φ q))) z :=
    Real.continuous_exp.continuousAt.comp (hU.neg.mul (Real.continuous_cos.continuousAt.comp hΦ))
  exact hE.mul (hm.sub hp)

end BrownianWinding

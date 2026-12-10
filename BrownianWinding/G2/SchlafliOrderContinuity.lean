import BrownianWinding.G2.SchlafliFirstKind
import BrownianWinding.YorAbelRayTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped Topology

private theorem continuous_schlafliCircle_order {u : ℝ} (hu : 0 < u) :
    Continuous (fun ν : ℝ => schlafliCircle ν u) := by
  rw [continuous_iff_continuousAt]
  intro ν
  unfold schlafliCircle ContinuousAt
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp u)
  · exact Filter.Eventually.of_forall fun a => by
      have h : Continuous (fun t : ℝ => Real.exp (u * Real.cos t) * Real.cos (a * t)) := by fun_prop
      exact h.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun a => ae_of_all _ fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (u * Real.cos t) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
        _ ≤ Real.exp u := by
          rw [mul_one, Real.exp_le_exp]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one _) hu.le
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun t _ =>
      (show Continuous (fun a : ℝ => Real.exp (u * Real.cos t) * Real.cos (a * t)) by fun_prop).tendsto ν

private theorem continuousOn_schlafliRay_order {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun ν : ℝ => schlafliRay ν u) (Ici 0) := by
  intro ν _
  unfold schlafliRay ContinuousWithinAt
  apply tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-u * Real.cosh t))
  · exact Filter.Eventually.of_forall fun a => by
      have h : Continuous (fun t : ℝ => Real.exp (-u * Real.cosh t - a * t)) := by fun_prop
      exact h.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 ≤ a)
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ fun t ht => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact sub_le_self _ (mul_nonneg ha ht.le)
  · exact integrableOn_negative_cosh_exp hu
  · exact ae_of_all _ fun t => by
      have h : ContinuousWithinAt (fun a : ℝ => Real.exp (-u * Real.cosh t - a * t))
          (Ici (0 : ℝ)) ν :=
        (show Continuous (fun a : ℝ => Real.exp (-u * Real.cosh t - a * t)) by fun_prop).continuousWithinAt
      exact h

theorem continuousOn_schlafliI_order {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun ν : ℝ => schlafliI ν u) (Ici 0) := by
  unfold schlafliI
  exact ((continuous_schlafliCircle_order hu).continuousOn.div_const Real.pi).sub
    (((show Continuous (fun ν : ℝ => Real.sin (Real.pi * ν) / Real.pi) by fun_prop).continuousOn).mul
      (continuousOn_schlafliRay_order hu))

/-- Removal of the exceptional integer orders for the classical identity. -/
theorem besselIFirst_eq_schlafliI_of_ae_order {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u)
    (hAE : (fun a => besselIFirst a u) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      fun a => schlafliI a u) : besselIFirst ν u = schlafliI ν u := by
  let M := ν + 1
  have hM : 0 < M := by dsimp [M]; linarith
  have hB := continuousOn_besselIFirst_order_Icc (M := M) hu hM.le
  have hS : ContinuousOn (fun a : ℝ => schlafliI a u) (Icc 0 M) :=
    (continuousOn_schlafliI_order hu).mono Icc_subset_Ici_self
  have hOpenAE : (fun a => besselIFirst a u) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 M)]
      fun a => schlafliI a u := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hAE
  have hOpen := Measure.eqOn_Ioo_of_ae_eq (volume : Measure ℝ)
    hOpenAE
    (hB.mono Ioo_subset_Icc_self) (hS.mono Ioo_subset_Icc_self)
  have hClosed : (Icc (0 : ℝ) M) ⊆ closure (Ioo 0 M) := by
    rw [closure_Ioo (ne_of_lt hM)]
  exact hOpen.of_subset_closure hB hS Ioo_subset_Icc_self hClosed ⟨hν, by dsimp [M]; linarith⟩

/-- The Schläfli representation holds at every nonnegative real order,
including zero and all positive integers. -/
theorem besselIFirst_eq_schlafliI {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    besselIFirst ν u = schlafliI ν u := by
  apply besselIFirst_eq_schlafliI_of_ae_order hν hu
  filter_upwards [ae_schlafli_eq_besselIFirst hu] with a ha
  exact ha.symm

/-- The closed-interval Schläfli formula at every nonnegative real order. -/
theorem besselIFirst_eq_schlafli_abelform {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    besselIFirst ν u = (1 / Real.pi) *
      (∫ t in Icc (0 : ℝ) Real.pi, Real.exp (u * Real.cos t) * Real.cos (ν * t)) -
      (Real.sin (Real.pi * ν) / Real.pi) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t - ν * t)) := by
  rw [besselIFirst_eq_schlafliI hν hu, schlafliI, schlafliCircle, schlafliRay,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]
  ring

#print axioms besselIFirst_eq_schlafliI_of_ae_order
#print axioms besselIFirst_eq_schlafliI
#print axioms besselIFirst_eq_schlafli_abelform

end BrownianWinding

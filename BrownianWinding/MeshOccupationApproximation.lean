import BrownianWinding.MeshCore
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import BrownianWinding.OccupationMeasureFacts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

/-- Left-endpoint Riemann sum for the unit-time occupation of a mesh path. -/
noncomputable def meshOccupationSum {n : ℕ} (f : ℂ →ᵇ ℝ) (z : Vertices n) : ℝ :=
  meshStep n * ∑ i : Fin (meshSize n), f (z i.castSucc)

theorem measurable_meshOccupationSum {n : ℕ} (f : ℂ →ᵇ ℝ) :
    Measurable (meshOccupationSum (n := n) f) := by
  unfold meshOccupationSum
  exact (Finset.measurable_fun_sum _ (fun i _ =>
    f.continuous.measurable.comp (measurable_pi_apply i.castSucc))).const_mul _

/-- If each short subpath stays within radius r of its left vertex, the
unit-time occupation and its mesh sum differ by at most the Lipschitz
constant times r. -/
theorem meshOccupation_close_of_staysIn {n : ℕ} (hN : 0 < meshSize n)
    {w : PlanarPath} {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ i : Fin (meshSize n), meshRestriction w i ∈
      staysIn (Metric.ball (meshVertices w n i.castSucc) r))
    (f : ℂ →ᵇ ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) :
    |(∫ y, f y ∂occupationMeasure 1 w) - meshOccupationSum f (meshVertices w n)| ≤
      (L : ℝ) * r := by
  let N := meshSize n
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let a (j : ℕ) : ℝ := (j : ℝ) / N
  let clamp := projIcc (0 : ℝ) 1 (by norm_num : (0 : ℝ) ≤ 1)
  let F (t : ℝ) := f (w (clamp t))
  have hF : Continuous F := f.continuous.comp (w.continuous.comp continuous_projIcc)
  have hUnit (t : unitInterval) : clamp t = t := Set.projIcc_val (zero_le_one : (0 : ℝ) ≤ 1) t
  have hIntegral : (∫ y, f y ∂occupationMeasure 1 w) = ∫ t in (0 : ℝ)..1, F t := by
    rw [occupation_integral_time, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    have hFresp : (fun t : unitInterval => f (w t)) = fun t : unitInterval => F t := by
      funext t
      change f (w t) = f (w (clamp t))
      rw [hUnit]
    rw [hFresp]
    unfold normalizedTimeMeasure
    rw [integral_subtype_comap measurableSet_Icc, intervalIntegral.integral_of_le (by norm_num),
      integral_Icc_eq_integral_Ioc]
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, hN'.ne']
  have hPartition :
      (∑ j ∈ Finset.range N, ∫ t in a j..a (j + 1), F t) =
        ∫ t in (0 : ℝ)..1, F t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ =>
      hF.intervalIntegrable (a j) (a (j + 1))), ha0, haN]
  have hWidth (j : ℕ) : a (j + 1) - a j = meshStep n := by
    simp only [a, Nat.cast_add, Nat.cast_one, meshStep, N]
    ring
  have hFconst (i : Fin N) :
      (∫ _t in a i.val..a (i.val + 1), f (meshVertices w n i.castSucc)) =
        meshStep n * f (meshVertices w n i.castSucc) := by
    rw [intervalIntegral.integral_const, hWidth, smul_eq_mul]
  have hLocal (i : Fin N) :
      |(∫ t in a i.val..a (i.val + 1), F t) -
        meshStep n * f (meshVertices w n i.castSucc)| ≤ meshStep n * ((L : ℝ) * r) := by
    rw [← hFconst i, ← intervalIntegral.integral_sub
      (hF.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), ← Real.norm_eq_abs]
    have ha : a i.val ≤ a (i.val + 1) := by
      apply div_le_div_of_nonneg_right _ hN'.le
      exact_mod_cast Nat.le_succ i.val
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (L : ℝ) * r) ?_).trans_eq ?_
    · intro t ht
      rw [uIoc_of_le ha] at ht
      have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.isLt
      have ht₀ : 0 ≤ t := (div_nonneg (Nat.cast_nonneg _) hN'.le).trans ht.1.le
      have ht₁ : t ≤ 1 := ht.2.trans (by
        dsimp [a]
        apply (div_le_iff₀ hN').2
        simpa only [one_mul, Nat.cast_add, Nat.cast_one] using hi)
      have hS0 : 0 ≤ (N : ℝ) * t - i.val := by
        have h := (div_le_iff₀ hN').1 ht.1.le
        linarith only [h]
      have hS1 : (N : ℝ) * t - i.val ≤ 1 := by
        have h := (le_div_iff₀ hN').1 ht.2
        push_cast at h
        linarith only [h]
      let s : unitInterval := ⟨(N : ℝ) * t - i.val, hS0, hS1⟩
      have hCell : meshRestriction w i s = w (clamp t) := by
        rw [show clamp t = (⟨t, ht₀, ht₁⟩ : unitInterval) from hUnit ⟨t, ht₀, ht₁⟩]
        unfold meshRestriction
        change w ⟨_, _⟩ = w ⟨t, ht₀, ht₁⟩
        congr 1
        apply Subtype.ext
        change ((i.val : ℝ) + ((N : ℝ) * t - i.val)) / N = t
        field_simp [hN'.ne'] <;> ring
      have hDist : dist (w (clamp t)) (meshVertices w n i.castSucc) ≤ r := by
        rw [← hCell]
        exact (hw i s).le
      change ‖f (w (clamp t)) - f (meshVertices w n i.castSucc)‖ ≤ _
      rw [← dist_eq_norm]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hDist L.2)
    · rw [abs_of_nonneg (sub_nonneg.mpr ha), hWidth, mul_comm]
  rw [hIntegral, ← hPartition, ← Fin.sum_univ_eq_sum_range,
    meshOccupationSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin N, |(∫ t in a i.val..a (i.val + 1), F t) -
        meshStep n * f (meshVertices w n i.castSucc)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, meshStep n * ((L : ℝ) * r) := Finset.sum_le_sum (fun i _ => hLocal i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, meshStep, N]
      field_simp [show (meshSize n : ℝ) ≠ 0 from hN'.ne']

#print axioms meshOccupation_close_of_staysIn

end BrownianWinding

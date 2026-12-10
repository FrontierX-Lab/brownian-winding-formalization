import BrownianWinding.BesselLaplaceTest
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp

namespace BrownianWinding

open Filter Set
open scoped Topology

/-- A nonnegative radial power times a genuine Gaussian has a finite uniform bound. -/
theorem exists_gaussian_radial_sup_bound {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ∃ K ≥ 0, ∀ r ≥ 0, r ^ a * Real.exp (-c * r ^ 2) ≤ K := by
  let f (r : ℝ) := r ^ a * Real.exp (-c * r ^ 2)
  have hLim : Tendsto f atTop (𝓝 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hc a).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp <| tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (hLim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hExp : Continuous (fun r : ℝ => -c * r ^ 2) := by fun_prop
  have hCont : Continuous f := (Real.continuous_rpow_const ha).mul
    (Real.continuous_exp.comp hExp)
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (max 0 R))).bddAbove_image hCont.continuousOn
  refine ⟨max K 1, (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _), ?_⟩
  intro r hr
  by_cases hSmall : r ≤ max 0 R
  · exact (hK ⟨r, ⟨hr, hSmall⟩, rfl⟩).trans (le_max_left _ _)
  · exact (le_of_lt (hR r ((le_max_right 0 R).trans (le_of_not_ge hSmall)))).trans (le_max_right _ _)

/-- The explicit radial backward test, including its radial power, has a
uniform bound on the whole physical time interval and all radial coordinates. -/
theorem exists_backward_laplace_radial_bound {a q T : ℝ}
    (ha : 0 ≤ a) (hq : 0 < q) (hT : 0 ≤ T) :
    ∃ K ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ r ≥ 0,
      r ^ a * squaredBesselLaplaceTest (2 * (a + 1)) q T t (r ^ 2) ≤ K := by
  let A₀ := 1 + 2 * q * T
  let c := q / A₀
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hc : 0 < c := div_pos hq hA₀
  obtain ⟨K, hK, hBound⟩ := exists_gaussian_radial_sup_bound ha hc
  refine ⟨K, hK, ?_⟩
  intro t ht r hr
  let A := laplaceDenom q T t
  have hA1 : 1 ≤ A := by
    dsimp [A, laplaceDenom]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.2 ht.2))
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hAA₀ : A ≤ A₀ := by
    dsimp [A, A₀, laplaceDenom]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ ht.1) (by positivity))
  have hLog : -(2 * (a + 1) / 2) * Real.log A ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg hA1)
  have hSlope : c * r ^ 2 ≤ q * r ^ 2 / A := by
    calc
      c * r ^ 2 = q * r ^ 2 / A₀ := by dsimp [c]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hA hAA₀
  have hLaplace : squaredBesselLaplaceTest (2 * (a + 1)) q T t (r ^ 2) ≤ Real.exp (-c * r ^ 2) := by
    unfold squaredBesselLaplaceTest
    change Real.exp (-(2 * (a + 1) / 2) * Real.log A - q * r ^ 2 / A) ≤ Real.exp (-c * r ^ 2)
    exact Real.exp_le_exp.2 (by linarith only [hLog, hSlope])
  exact (mul_le_mul_of_nonneg_left hLaplace (Real.rpow_nonneg hr _)).trans (hBound r hr)

/-- The backward radial test at the initial time equals the elementary
Laplace normalizer and Gaussian factor. -/
theorem squaredBesselLaplaceTest_initial_explicit {a q T : ℝ} (hq : 0 ≤ q) (hT : 0 ≤ T) (r : ℝ) :
    squaredBesselLaplaceTest (2 * (a + 1)) q T 0 (r ^ 2) =
      (1 + 2 * q * T) ^ (-(a + 1)) * Real.exp (-(q * r ^ 2) / (1 + 2 * q * T)) := by
  have hA : 0 < 1 + 2 * q * T := by positivity
  rw [squaredBesselLaplaceTest, laplaceDenom, sub_zero, Real.rpow_def_of_pos hA, ← Real.exp_add]
  congr 1
  ring

#print axioms exists_backward_laplace_radial_bound
#print axioms squaredBesselLaplaceTest_initial_explicit

end BrownianWinding

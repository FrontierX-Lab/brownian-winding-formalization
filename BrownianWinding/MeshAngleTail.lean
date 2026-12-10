import BrownianWinding.MeshWindingEventually
import BrownianWinding.WienerSampledAngleTail
import BrownianWinding.MeshCore
import BrownianWinding.MeshGrid
import BrownianWinding.MeshOverlapHalf
import BrownianWinding.MeshOverlapScales
import BrownianWinding.MeshRangeIncrements
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import BrownianWinding.GaussianWalkKac
import BrownianWinding.GaussianWalkPotential
import BrownianWinding.MeshDisintegration
import BrownianWinding.BridgeKernel
import BrownianWinding.ConfinementGeneric
import BrownianWinding.SampledWienerOccupation

/-! The angular increment tail on equally spaced Wiener samples. -/

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

private theorem angularVarianceCap_le_inverseSquareTest_scaled {h : ℝ} (hh : 0 < h) (z y : ℂ) :
    min 1 (h / ‖z - y‖ ^ 2) ≤ inverseSquareTest ((Real.sqrt h)⁻¹ • (z - y)) := by
  let d := z - y
  let c := (Real.sqrt h)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 hh)
  change min 1 (h / ‖d‖ ^ 2) ≤ inverseSquareTest (c • d)
  by_cases hd : d = 0
  · simp [hd, inverseSquareTest]
  · have hcd : c • d ≠ 0 := smul_ne_zero hc.ne' hd
    have hcSq : c ^ 2 = h⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt hh.le]
    have hRecip : 1 / (c * ‖d‖) ^ 2 = h / ‖d‖ ^ 2 := by
      rw [mul_pow, hcSq]
      field_simp [hh.ne', (norm_pos_iff.mpr hd).ne']
      <;> ring
    rw [inverseSquareTest, if_neg hcd, norm_smul, Real.norm_of_nonneg hc.le, hRecip]

/-- The angular variance occupation for actual Wiener samples has the Gaussian-walk Kac tail. -/
theorem sampledWiener_inverseSquare_cap_tail {m : ℕ} {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (t : Fin (m + 1) → unitInterval) (ht : Monotone t) (ht0 : t 0 = 0)
    {h : ℝ} (hh : 0 < h) (hstep : ∀ i : Fin m, (t i.succ : ℝ) - (t i.castSucc : ℝ) = h)
    (y : ℂ) (U a : ℝ) (hU : 0 < U) (ha : 0 ≤ a)
    (hPot : ∀ x, walkPotential m (fun z => inverseSquareTest (z - (Real.sqrt h)⁻¹ • y)) x ≤ U) :
    μ {w | 2 * U * a < leftEndpointSum (fun z => min 1 (h / ‖z - y‖ ^ 2))
      (fun i => w (t i))} ≤ ENNReal.ofReal (2 * Real.exp (-a)) := by
  let c := (Real.sqrt h)⁻¹
  let f (z : ℂ) := inverseSquareTest (z - c • y)
  have hf : Measurable f := measurable_inverseSquareTest.comp (measurable_id.sub_const _)
  have hf01 (z : ℂ) : 0 ≤ f z ∧ f z ≤ 1 :=
    ⟨inverseSquareTest_nonneg _, inverseSquareTest_le_one _⟩
  refine (measure_mono ?_).trans (sampledWiener_rescaled_test_tail hμ t ht ht0 hh hstep f hf hf01 U a hU ha hPot)
  intro w hw
  change 2 * U * a < leftEndpointSum (fun z => min 1 (h / ‖z - y‖ ^ 2)) (fun i => w (t i)) at hw
  refine hw.trans_le (Finset.sum_le_sum fun i _ => ?_)
  change min 1 (h / ‖w (t i.castSucc) - y‖ ^ 2) ≤ inverseSquareTest (c • w (t i.castSucc) - c • y)
  rw [← smul_sub]
  exact angularVarianceCap_le_inverseSquareTest_scaled hh (w (t i.castSucc)) y

/-- Extend a finite sequence of sample times by holding its final time fixed. -/
private def extendSampledTimes {m : ℕ} (t : Fin (m + 1) → unitInterval) (j : ℕ) : unitInterval :=
  t ⟨min j m, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem extendSampledTimes_left {m : ℕ} (t : Fin (m + 1) → unitInterval) (i : Fin m) :
    extendSampledTimes t i.val = t i.castSucc := by
  unfold extendSampledTimes
  congr 1
  apply Fin.ext
  exact min_eq_left i.isLt.le

private theorem extendSampledTimes_right {m : ℕ} (t : Fin (m + 1) → unitInterval) (i : Fin m) :
    extendSampledTimes t (i.val + 1) = t i.succ := by
  unfold extendSampledTimes
  congr 1
  apply Fin.ext
  exact min_eq_left (Nat.succ_le_of_lt i.isLt)

/-- At each nonzero point the sampled motion angles have a uniform square-logarithmic tail. -/
theorem sampledWiener_angleTail_polynomial (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ β : ℝ, 0 < β → ∃ B > 0, ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      ∀ {m : ℕ}, m ≤ meshSize n → ∀ t : Fin (m + 1) → unitInterval,
      Monotone t → t 0 = 0 → ∀ {h : ℝ}, 0 < h →
      (∀ i : Fin m, (t i.succ : ℝ) - (t i.castSucc : ℝ) = h) → ∀ {y : ℂ}, y ≠ 0 →
      μ {w | B * (Real.log (n : ℝ)) ^ 2 < |∑ i : Fin m,
        Complex.arg ((w (t i.succ) - y) / (w (t i.castSucc) - y))|} ≤
        ENNReal.ofReal (4 * (n : ℝ) ^ (-(β + 84))) := by
  intro β hβ
  obtain ⟨Cvar, hCvar, hFreedman⟩ := sampledWienerAngle_freedman
  obtain ⟨Cpot, hCpot, hPot⟩ := gaussianWalk_potential_bounds
  let A := β + 84
  let V := 2 * Cvar * (144 * Cpot) * A
  let B := 2 * Real.sqrt (A * V)
  have hA : 0 < A := by dsimp [A]; linarith only [hβ]
  have hV : 0 < V := by positivity
  have hB : 0 < B := by positivity
  have hB₂ : B ^ 2 = 4 * (A * V) := by
    dsimp [B]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA.le hV.le)]
    ring
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (B * Real.pi / (2 * V)))
  refine ⟨B, hB, max 3 N₀, le_max_left _ _, ?_⟩
  intro n hn m hm t ht ht0 h hh hstep y hy
  have hn₃ : 3 ≤ n := (le_max_left _ _).trans hn
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hnR
  let L := Real.log (n : ℝ)
  let U := 144 * Cpot * L ^ 2
  let x := B * L ^ 2
  let v := V * L ^ 3
  have hL : 0 < L := Real.log_pos hnR
  have hU : 0 < U := by positivity
  have hx : 0 ≤ x := by positivity
  have hv : 0 < v := by positivity
  have hNle : (N₀ : ℝ) ≤ n := by exact_mod_cast (le_max_right 3 N₀).trans hn
  have hLogLarge : B * Real.pi / (2 * V) < L :=
    (Real.lt_log_iff_exp_lt hn₀).2 (hN₀.trans_le hNle)
  have hTilt : (x / (2 * v)) * Real.pi ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * v)]
    have hhπ := (div_le_iff₀ (by positivity : 0 < 2 * V)).1 hLogLarge.le
    calc
      x * Real.pi = (B * Real.pi) * L ^ 2 := by dsimp [x]; ring
      _ ≤ (L * (2 * V)) * L ^ 2 := mul_le_mul_of_nonneg_right hhπ (sq_nonneg _)
      _ = 1 * (2 * v) := by dsimp [v]; ring
  have hExponent : x ^ 2 / (4 * v) = A * L := by
    change (B * L ^ 2) ^ 2 / (4 * (V * L ^ 3)) = _
    rw [mul_pow, hB₂]
    field_simp [hV.ne', hL.ne']
    <;> ring
  have hPower : Real.exp (-(A * L)) = (n : ℝ) ^ (-A) := by
    rw [Real.rpow_def_of_pos hn₀]
    congr 1
    dsimp [L]
    ring
  let τ := extendSampledTimes t
  have hτ : Monotone τ := by
    intro j k hjk
    exact ht (min_le_min_right _ hjk)
  have hτStrict (j : ℕ) (hj : j < m) : τ j < τ (j + 1) := by
    let i : Fin m := ⟨j, hj⟩
    change (extendSampledTimes t i.val : ℝ) < (extendSampledTimes t (i.val + 1) : ℝ)
    rw [extendSampledTimes_left, extendSampledTimes_right]
    exact sub_pos.mp (by rw [hstep i]; exact hh)
  have hFred := hFreedman hμ m τ hτ hτStrict y hy hx hv hTilt
  rw [hExponent, hPower] at hFred
  have hLogM : Real.log ((m : ℝ) + 2) ≤ 12 * L :=
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 2)).trans
      (log_meshSize_add_two_le hn₃)
  have hmPlus : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hUCap (p : ℂ) : walkPotential m (fun z => inverseSquareTest (z - (Real.sqrt h)⁻¹ • y)) p ≤ U := by
    refine ((hPot m p ((Real.sqrt h)⁻¹ • y) 1 le_rfl).2).trans ?_
    calc
      _ ≤ Cpot * (12 * L) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg hmPlus) hLogM _) hCpot.le
      _ = U := by dsimp [U]; ring
  have hKac := sampledWiener_inverseSquare_cap_tail hμ t ht ht0 hh hstep y U (A * L)
    hU (mul_nonneg hA.le hL.le) hUCap
  rw [hPower] at hKac
  have hCap (w : PlanarPath) : (∑ j ∈ Finset.range m, sampledAngleVarianceCap τ y Cvar j w) =
      Cvar * leftEndpointSum (fun z => min 1 (h / ‖z - y‖ ^ 2)) (fun i => w (t i)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => sampledAngleVarianceCap τ y Cvar j w),
      leftEndpointSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sampledAngleVarianceCap, τ, extendSampledTimes_left, extendSampledTimes_right, hstep]
  have hvKac : v = Cvar * (2 * U * (A * L)) := by dsimp [v, V, U]; ring
  have hVar : μ {w | v < ∑ j ∈ Finset.range m, sampledAngleVarianceCap τ y Cvar j w} ≤
      ENNReal.ofReal (2 * (n : ℝ) ^ (-A)) := by
    simpa only [hCap, hvKac, mul_lt_mul_iff_right₀ hCvar] using hKac
  have hTail := measure_sampledAngle_abs_tail_of_freedman hFred hVar
  have hSum (w : PlanarPath) : (∑ j ∈ Finset.range m, sampledAngleIncrement τ y j w) =
      ∑ i : Fin m, Complex.arg ((w (t i.succ) - y) / (w (t i.castSucc) - y)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => sampledAngleIncrement τ y j w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sampledAngleIncrement, τ, extendSampledTimes_left, extendSampledTimes_right]
  simp_rw [hSum] at hTail
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hTail
  convert hTail using 1
  congr 1
  dsimp [A]
  ring

end BrownianWinding

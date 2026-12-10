import BrownianWinding.UniformLimitFromLocalBounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UnitInterval

namespace BrownianWinding

open Filter
open scoped NNReal Topology

/-- The dyadic time with integer index `i` at mesh level `n`. -/
noncomputable def dyadicSampleTime (n i : ℕ) : ℝ≥0 :=
  (i : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- The last dyadic mesh point at or before the given time. -/
noncomputable def dyadicFloorIndex (n : ℕ) (t : unitInterval) : ℕ :=
  ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊

/-- The step path obtained by sampling at the left dyadic mesh points. -/
noncomputable def dyadicFloorSample (w : ℝ≥0 → ℝ) (n : ℕ) (t : unitInterval) : ℝ :=
  w (dyadicSampleTime n (dyadicFloorIndex n t))

theorem dyadicFloorIndex_le (n : ℕ) (t : unitInterval) :
    dyadicFloorIndex n t ≤ 2 ^ n := by
  change ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ ≤ (2 : ℕ) ^ n
  apply Nat.floor_le_of_le
  push_cast
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left t.property.2 (by positivity : (0 : ℝ) ≤ 2 ^ n))

theorem dyadicFloorIndex_succ (n : ℕ) (t : unitInterval) :
    dyadicFloorIndex (n + 1) t = 2 * dyadicFloorIndex n t ∨
      dyadicFloorIndex (n + 1) t = 2 * dyadicFloorIndex n t + 1 := by
  let x := (2 : ℝ) ^ n * (t : ℝ)
  have hx : 0 ≤ x := mul_nonneg (by positivity) t.property.1
  have hx₂ : 0 ≤ 2 * x := mul_nonneg (by norm_num) hx
  have hLow : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := by
    apply (Nat.le_floor_iff hx₂).2
    push_cast
    linarith only [Nat.floor_le hx]
  have hHigh : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := by
    apply (Nat.floor_lt hx₂).2
    push_cast
    linarith only [Nat.lt_floor_add_one x]
  have hIndex : dyadicFloorIndex (n + 1) t = ⌊2 * x⌋₊ := by
    change ⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ = ⌊2 * x⌋₊
    rw [show (2 : ℝ) ^ (n + 1) * (t : ℝ) = 2 * x by
      dsimp only [x]
      rw [pow_succ]
      ring]
  rw [hIndex]
  change ⌊2 * x⌋₊ = 2 * ⌊x⌋₊ ∨ ⌊2 * x⌋₊ = 2 * ⌊x⌋₊ + 1
  omega

theorem dyadicSampleTime_double (n i : ℕ) :
    dyadicSampleTime (n + 1) (2 * i) = dyadicSampleTime n i := by
  simp only [dyadicSampleTime, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  rw [mul_comm (2 : ℝ≥0) (i : ℝ≥0)]
  exact mul_div_mul_right _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)

/-- The sampled time is at most one mesh width before the target time. -/
theorem dyadicFloorSampleTime_error (n : ℕ) (t : unitInterval) :
    0 ≤ (t : ℝ) - (dyadicSampleTime n (dyadicFloorIndex n t) : ℝ) ∧
      (t : ℝ) - (dyadicSampleTime n (dyadicFloorIndex n t) : ℝ) < 1 / (2 : ℝ) ^ n := by
  have hPow : (0 : ℝ) < 2 ^ n := by positivity
  have hLow : (dyadicFloorIndex n t : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) :=
    Nat.floor_le (mul_nonneg hPow.le t.property.1)
  have hHigh : (2 : ℝ) ^ n * (t : ℝ) < (dyadicFloorIndex n t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  simp only [dyadicSampleTime, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hPow).2 (by simpa only [mul_comm] using hLow)), ?_⟩
  have hUpper : (t : ℝ) < ((dyadicFloorIndex n t : ℝ) + 1) / (2 : ℝ) ^ n :=
    (lt_div_iff₀ hPow).2 (by simpa only [mul_comm] using hHigh)
  rw [add_div] at hUpper
  linarith only [hUpper]

private theorem natFloor_adjacent_of_abs_sub_lt_one {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x - y| < 1) :
    ⌊x⌋₊ = ⌊y⌋₊ ∨ ⌊x⌋₊ + 1 = ⌊y⌋₊ ∨ ⌊y⌋₊ + 1 = ⌊x⌋₊ := by
  have hxy : (⌊x⌋₊ : ℝ) < (⌊y⌋₊ : ℝ) + 2 := by
    linarith only [Nat.floor_le hx, Nat.lt_floor_add_one y, (abs_lt.mp h).2]
  have hyx : (⌊y⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) + 2 := by
    linarith only [Nat.floor_le hy, Nat.lt_floor_add_one x, (abs_lt.mp h).1]
  have hxy' : ⌊x⌋₊ < ⌊y⌋₊ + 2 := by exact_mod_cast hxy
  have hyx' : ⌊y⌋₊ < ⌊x⌋₊ + 2 := by exact_mod_cast hyx
  omega

theorem dyadicFloorIndex_adjacent (n : ℕ) (s t : unitInterval)
    (hst : dist s t < 1 / (2 : ℝ) ^ n) :
    dyadicFloorIndex n s = dyadicFloorIndex n t ∨
      dyadicFloorIndex n s + 1 = dyadicFloorIndex n t ∨
      dyadicFloorIndex n t + 1 = dyadicFloorIndex n s := by
  have hPow : (0 : ℝ) < 2 ^ n := by positivity
  have hDist : |(s : ℝ) - (t : ℝ)| < 1 / (2 : ℝ) ^ n := by
    change dist (s : ℝ) (t : ℝ) < _ at hst
    simpa only [Real.dist_eq] using hst
  unfold dyadicFloorIndex
  apply natFloor_adjacent_of_abs_sub_lt_one
    (mul_nonneg hPow.le s.property.1) (mul_nonneg hPow.le t.property.1)
  rw [← mul_sub, abs_mul, abs_of_pos hPow, mul_comm]
  exact (lt_div_iff₀ hPow).1 hDist

/-- Summably small adjacent dyadic increments give a continuous uniform
limit of the floor-sampled paths. -/
theorem exists_continuous_tendstoUniformly_dyadicFloor (w : ℝ≥0 → ℝ) (r : ℕ → ℝ)
    (hr : Summable r)
    (hAdjacent : ∀ᶠ n in atTop, ∀ i < 2 ^ n,
      dist (w (dyadicSampleTime n i)) (w (dyadicSampleTime n (i + 1))) ≤ r n) :
    ∃ u : unitInterval → ℝ, Continuous u ∧ TendstoUniformly (dyadicFloorSample w) u atTop := by
  let R (n : ℕ) := r n + r (n + 1)
  have hR : Summable R := hr.add ((summable_nat_add_iff 1).2 hr)
  have hNext : ∀ᶠ n in atTop, ∀ i < 2 ^ (n + 1),
      dist (w (dyadicSampleTime (n + 1) i)) (w (dyadicSampleTime (n + 1) (i + 1))) ≤ r (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually hAdjacent
  refine exists_continuous_tendstoUniformly_of_local_bounds (dyadicFloorSample w) R hR ?_ ?_
  · filter_upwards [hAdjacent, hNext] with n hn hnNext
    intro t
    have h₀ : 0 ≤ r n := dist_nonneg.trans (hn 0 (by positivity))
    have h₁ : 0 ≤ r (n + 1) := dist_nonneg.trans (hnNext 0 (by positivity))
    let i := dyadicFloorIndex n t
    unfold dyadicFloorSample
    change dist (w (dyadicSampleTime n i))
      (w (dyadicSampleTime (n + 1) (dyadicFloorIndex (n + 1) t))) ≤ R n
    rcases dyadicFloorIndex_succ n t with h | h
    · rw [h, dyadicSampleTime_double, dist_self]
      exact add_nonneg h₀ h₁
    · have hi : 2 * i < 2 ^ (n + 1) := by
        have hBound := dyadicFloorIndex_le (n + 1) t
        rw [h] at hBound
        change 2 * i + 1 ≤ 2 ^ (n + 1) at hBound
        omega
      rw [h, ← dyadicSampleTime_double n i]
      exact (hnNext (2 * i) hi).trans (le_add_of_nonneg_left h₀)
  · intro t
    filter_upwards [hAdjacent, hNext] with n hn hnNext
    have h₀ : 0 ≤ r n := dist_nonneg.trans (hn 0 (by positivity))
    have h₁ : 0 ≤ r (n + 1) := dist_nonneg.trans (hnNext 0 (by positivity))
    refine Metric.eventually_nhds_iff.2 ⟨1 / (2 : ℝ) ^ n, by positivity, ?_⟩
    intro s hs
    have hBoundS := dyadicFloorIndex_le n s
    have hBoundT := dyadicFloorIndex_le n t
    unfold dyadicFloorSample
    rcases dyadicFloorIndex_adjacent n s t hs with h | h | h
    · rw [h, dist_self]
      exact add_nonneg h₀ h₁
    · have hi : dyadicFloorIndex n s < 2 ^ n := by omega
      rw [← h]
      exact (hn _ hi).trans (le_add_of_nonneg_right h₁)
    · have hi : dyadicFloorIndex n t < 2 ^ n := by omega
      rw [← h, dist_comm]
      exact (hn _ hi).trans (le_add_of_nonneg_right h₁)

#print axioms dyadicFloorIndex_succ
#print axioms dyadicFloorIndex_adjacent
#print axioms dyadicFloorSampleTime_error
#print axioms exists_continuous_tendstoUniformly_dyadicFloor

end BrownianWinding

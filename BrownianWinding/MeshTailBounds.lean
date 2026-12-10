import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open scoped ENNReal

/-- The exponential error term in §7 is smaller than every inverse power
throughout the high-level range. -/
theorem meshExponentialTail_le_rpow {C : ℝ} (hC : 0 < C) (β : ℝ) :
    ∃ D > 0, ∀ x : ℝ, 3 ≤ x →
      Real.exp (-(x ^ 4 * (Real.log x) ^ 24 / C)) ≤ D * x ^ (-β) := by
  let d := (Real.log 3) ^ 24 / C
  have hd : 0 < d := div_pos
    (pow_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3)) _) hC
  obtain ⟨m, hm⟩ := exists_nat_gt β
  refine ⟨(m.factorial : ℝ) / d ^ m, by positivity, ?_⟩
  intro x hx
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hLog : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLog₀ : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hPow : x ≤ x ^ 4 := by
    have h3 : 1 ≤ x ^ 3 := one_le_pow₀ hx₁
    calc
      x = x * 1 := (mul_one _).symm
      _ ≤ x * x ^ 3 := mul_le_mul_of_nonneg_left h3 hx₀.le
      _ = x ^ 4 := by ring
  have he : d * x ≤ x ^ 4 * (Real.log x) ^ 24 / C := by
    have hlogs : (Real.log 3) ^ 24 ≤ (Real.log x) ^ 24 :=
      pow_le_pow_left₀ hLog₀ hLog _
    dsimp [d]
    rw [div_mul_eq_mul_div, mul_comm ((Real.log 3) ^ 24) x]
    apply div_le_div_of_nonneg_right _ hC.le
    exact mul_le_mul hPow hlogs (by positivity) (by positivity)
  have hFact : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hBase := Real.pow_div_factorial_le_exp (d * x) (mul_nonneg hd.le hx₀.le) m
  calc
    _ ≤ Real.exp (-(d * x)) := Real.exp_le_exp.mpr (neg_le_neg he)
    _ ≤ ((d * x) ^ m / (m.factorial : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (div_pos (pow_pos (mul_pos hd hx₀) _) hFact) hBase
    _ = ((m.factorial : ℝ) / d ^ m) * x ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg hx₀.le, Real.rpow_natCast, mul_pow]
      field_simp [hd.ne', hx₀.ne', hFact.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)) (by positivity)

end BrownianWinding

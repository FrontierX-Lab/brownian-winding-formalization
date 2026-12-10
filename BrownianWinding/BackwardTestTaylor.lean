import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.NormNum

namespace BrownianWinding

open Set

/-- The third derivative along a unit-parameter step controls the remainder
after the second-order deterministic expansion. -/
theorem unitSegment_taylor_order_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {C : ℝ} (hf : ContDiffOn ℝ 3 f (Icc 0 1))
    (hC : ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 3 f (Icc 0 1) x‖ ≤ C) :
    ‖f 1 - (f 0 + iteratedDerivWithin 1 f (Icc 0 1) 0 +
      (1 / 2 : ℝ) • iteratedDerivWithin 2 f (Icc 0 1) 0)‖ ≤ C / 2 := by
  have h := taylor_mean_remainder_bound (n := 2) (a := (0 : ℝ)) (b := 1)
    (x := 1) (by norm_num) hf (by simp) hC
  norm_num [taylorWithinEval_succ] at h ⊢
  exact h

#print axioms unitSegment_taylor_order_two

end BrownianWinding

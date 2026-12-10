import BrownianWinding.MeshCore

namespace BrownianWinding

theorem meshSize_bounds (n : ℕ) : n ^ 10 ≤ meshSize n ∧ meshSize n ≤ n ^ 10 + 1 := by
  unfold meshSize
  omega

theorem meshSize_pos {n : ℕ} (hn : 0 < n) : 0 < meshSize n :=
  (pow_pos hn _).trans_le (meshSize_bounds n).1

theorem meshStep_mul_size {n : ℕ} (hn : 0 < n) :
    meshStep n * (meshSize n : ℝ) = 1 := by
  unfold meshStep
  refine div_mul_cancel₀ _ ?_
  exact_mod_cast (meshSize_pos hn).ne'

end BrownianWinding

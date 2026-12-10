import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Filter Set
open scoped Topology

private theorem positive_eq_const_of_derivative_zero {f : ℝ → ℝ} {c : ℝ}
    (hDeriv : ∀ x : ℝ, 0 < x → HasDerivAt f 0 x) (hLimit : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    ∀ x : ℝ, 0 < x → f x = c := by
  obtain ⟨v, hv⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (s := Ioi (0 : ℝ)) isPreconnected_Ioi
    (fun x hx => (hDeriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hDeriv x hx).deriv)
  have hV : Tendsto f (𝓝[>] 0) (𝓝 v) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (hv x hx).symm
  have hcv : c = v := tendsto_nhds_unique hLimit hV
  intro x hx
  exact (hv x hx).trans hcv.symm

/-- Two solutions of the modified Bessel equation with the same regular
normalization at zero agree, by the weighted Wronskian and the quotient rule. -/
theorem eq_of_modifiedBessel_regular {ν : ℝ} {f f₁ f₂ g g₁ g₂ : ℝ → ℝ}
    (hF : ∀ x : ℝ, 0 < x → HasDerivAt f (f₁ x) x)
    (hF₁ : ∀ x : ℝ, 0 < x → HasDerivAt f₁ (f₂ x) x)
    (hG : ∀ x : ℝ, 0 < x → HasDerivAt g (g₁ x) x)
    (hG₁ : ∀ x : ℝ, 0 < x → HasDerivAt g₁ (g₂ x) x)
    (hEqF : ∀ x : ℝ, 0 < x → x ^ 2 * f₂ x + x * f₁ x = (x ^ 2 + ν ^ 2) * f x)
    (hEqG : ∀ x : ℝ, 0 < x → x ^ 2 * g₂ x + x * g₁ x = (x ^ 2 + ν ^ 2) * g x)
    (hF0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (hG0 : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hF₁0 : Tendsto (fun x => x * f₁ x) (𝓝[>] 0) (𝓝 0))
    (hG₁0 : Tendsto (fun x => x * g₁ x) (𝓝[>] 0) (𝓝 0))
    (hGPos : ∀ x : ℝ, 0 < x → 0 < g x)
    (hRatio0 : Tendsto (fun x => f x / g x) (𝓝[>] 0) (𝓝 1)) :
    ∀ x : ℝ, 0 < x → f x = g x := by
  let W (x : ℝ) := x * (f₁ x * g x - f x * g₁ x)
  have hWDeriv (x : ℝ) (hx : 0 < x) : HasDerivAt W 0 x := by
    have h := (hasDerivAt_id x).mul (((hF₁ x hx).mul (hG x hx)).sub ((hF x hx).mul (hG₁ x hx)))
    have hZero : f₁ x * g x - f x * g₁ x +
        x * (f₂ x * g x + f₁ x * g₁ x - (f₁ x * g₁ x + f x * g₂ x)) = 0 := by
      suffices hm : x * (f₁ x * g x - f x * g₁ x +
          x * (f₂ x * g x + f₁ x * g₁ x - (f₁ x * g₁ x + f x * g₂ x))) = 0 from
        (mul_eq_zero.mp hm).resolve_left hx.ne'
      linear_combination g x * hEqF x hx - f x * hEqG x hx
    have hForm : (id * (f₁ * g - f * g₁)) = W := by
      funext r
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq, W]
    rw [← hForm]
    simpa only [Pi.sub_apply, Pi.mul_apply, id_eq, one_mul, hZero] using h
  have hWLim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have h := (hF₁0.mul hG0).sub (hF0.mul hG₁0)
    have hEq : (fun x => x * f₁ x * g x - f x * (x * g₁ x)) = W := by
      funext x
      dsimp [W]
      ring
    simpa only [zero_mul, sub_self, hEq] using h
  have hW0 := positive_eq_const_of_derivative_zero hWDeriv hWLim
  have hRDeriv (x : ℝ) (hx : 0 < x) : HasDerivAt (fun r => f r / g r) 0 x := by
    have hg := (hGPos x hx).ne'
    have hCross : f₁ x * g x - f x * g₁ x = 0 :=
      (mul_eq_zero.mp (hW0 x hx)).resolve_left hx.ne'
    have hForm : (fun r => f r / g r) = f / g := by
      funext r
      simp only [Pi.div_apply]
    rw [hForm]
    simpa only [hCross, zero_div] using (hF x hx).div (hG x hx) hg
  intro x hx
  have hRatio := positive_eq_const_of_derivative_zero hRDeriv hRatio0 x hx
  exact (div_eq_iff (hGPos x hx).ne').1 hRatio |>.trans (one_mul _)

#print axioms eq_of_modifiedBessel_regular

end BrownianWinding

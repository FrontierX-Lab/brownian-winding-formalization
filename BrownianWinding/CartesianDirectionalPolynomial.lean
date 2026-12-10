import BrownianWinding.AffineSegmentDerivative
import BrownianWinding.BackwardChartPolynomial
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

namespace BrownianWinding

private theorem complex_cartesian_direction (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
  simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm

section Directional

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate the ambient second derivative on an ordered pair of directions. -/
def secondDerivativeEntry (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) E) (d e : X) : E :=
  H (Fin.cons d (fun _ => e))

private noncomputable def bilinearSecondDerivative
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) E) : X →L[ℝ] X →L[ℝ] E :=
  (continuousMultilinearCurryFin1 ℝ X E).toContinuousLinearEquiv.toContinuousLinearMap.comp H.curryLeft

private theorem bilinearSecondDerivative_apply
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) E) (d e : X) :
    bilinearSecondDerivative H d e = secondDerivativeEntry H d e := by
  change continuousMultilinearCurryFin1 ℝ X E (H.curryLeft d) e = _
  rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
  rfl

theorem secondDerivativeEntry_same
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) E) (d : X) :
    secondDerivativeEntry H d d = H (fun _ => d) := by
  unfold secondDerivativeEntry
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Cartesian coefficients give the linear derivative in any complex direction. -/
theorem linear_cartesian_direction (F : X →L[ℝ] E) (L : ℂ →L[ℝ] X) (d : ℂ) :
    F (L d) = cartesianLinearPart (F (L 1)) (F (L Complex.I)) d := by
  have hd : L d = d.re • L 1 + d.im • L Complex.I := by
    conv_lhs => rw [complex_cartesian_direction d]
    simp only [map_add, map_smul]
  rw [hd, map_add, map_smul, map_smul, cartesianLinearPart]

/-- Expanding a second Fréchet derivative in two Cartesian directions gives
the two diagonal coefficients and the sum of the mixed entries. -/
theorem secondDerivativeEntry_cartesian_diagonal
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) E) (L : ℂ →L[ℝ] X) (d : ℂ) :
    secondDerivativeEntry H (L d) (L d) =
      cartesianQuadraticPart (secondDerivativeEntry H (L 1) (L 1))
        (secondDerivativeEntry H (L 1) (L Complex.I) + secondDerivativeEntry H (L Complex.I) (L 1))
        (secondDerivativeEntry H (L Complex.I) (L Complex.I)) d := by
  let Q := bilinearSecondDerivative H
  let x := L 1
  let y := L Complex.I
  have hd : L d = d.re • x + d.im • y := by
    conv_lhs => rw [complex_cartesian_direction d]
    simp only [x, y, map_add, map_smul]
  simp only [← bilinearSecondDerivative_apply, cartesianQuadraticPart]
  change Q (L d) (L d) = d.re ^ 2 • Q x x + (d.re * d.im) • (Q x y + Q y x) + d.im ^ 2 • Q y y
  rw [hd]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_add, smul_smul, pow_two, mul_comm d.im d.re]
  abel

end Directional

#print axioms secondDerivativeEntry_cartesian_diagonal

end BrownianWinding

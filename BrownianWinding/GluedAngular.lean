import BrownianWinding.GluedPieces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace BrownianWinding

open Set
open scoped BigOperators

/-- Any continuous logarithm along the translated path computes its net lifted
angle. A constant shift matches its initial value to the canonical lift. -/
theorem angularIncrement_eq_of_log_lift (w : PlanarPath) (y : ℂ)
    (hy : y ∉ pathTrace w) (L : PlanarPath)
    (hL : ∀ t, Complex.exp (L t) = w t - y) :
    angularIncrement w y = (L 1 - L 0).im := by
  let W := logLift w y hy
  let d := W 0 - L 0
  let L' : PlanarPath := L + ContinuousMap.const unitInterval d
  have hw0 : w 0 - y ≠ 0 := sub_ne_zero.mpr (fun hz => hy ⟨0, hz⟩)
  have hed : Complex.exp d = 1 := by
    dsimp [d, W]
    rw [Complex.exp_sub, exp_logLift, hL, div_self hw0]
  have hcomp : (fun z : ℂ => (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ L' =
      (fun z : ℂ => (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ W := by
    funext t
    apply Subtype.ext
    change Complex.exp (L t + d) = Complex.exp (W t)
    rw [Complex.exp_add, hed, mul_one, hL, show Complex.exp (W t) = w t - y from exp_logLift _ _ _ _]
  have hfirst : L' 0 = W 0 := by
    change L 0 + (W 0 - L 0) = W 0
    abel
  have hfun := Complex.isCoveringMap_exp.eq_of_comp_eq L'.continuous W.continuous hcomp 0 hfirst
  have heq : L' = W := DFunLike.coe_injective hfun
  rw [angularIncrement, dif_pos hy]
  change (W 1 - W 0).im = (L 1 - L 0).im
  rw [← heq]
  change ((L 1 + d) - (L 0 + d)).im = (L 1 - L 0).im
  congr 1
  abel

private theorem meshCellParameter_continuous {n : ℕ} (i : Fin (meshSize n)) :
    Continuous (meshCellParameter i) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem meshCellParameter_zero {n : ℕ} (i : Fin (meshSize n)) :
    meshCellParameter i 0 = meshTime n i.castSucc := by
  apply Subtype.ext
  change ((i.val : ℝ) + ((0 : unitInterval) : ℝ)) / (meshSize n : ℝ) = (i.castSucc.val : ℝ) / (meshSize n : ℝ)
  simp

private theorem meshCellParameter_one {n : ℕ} (i : Fin (meshSize n)) :
    meshCellParameter i 1 = meshTime n i.succ := by
  apply Subtype.ext
  change ((i.val : ℝ) + ((1 : unitInterval) : ℝ)) / (meshSize n : ℝ) = (i.succ.val : ℝ) / (meshSize n : ℝ)
  simp

private theorem meshTime_zero (n : ℕ) : meshTime n 0 = 0 := by
  apply Subtype.ext
  simp [meshTime]

private theorem meshTime_last {n : ℕ} (hn : 0 < meshSize n) :
    meshTime n (Fin.last (meshSize n)) = 1 := by
  apply Subtype.ext
  change (meshSize n : ℝ) / (meshSize n : ℝ) = 1
  exact div_self (by exact_mod_cast hn.ne')

/-- Angular increments add along the glued path. Each mesh-time restriction
of its logarithm is a logarithm of the corresponding bridge, and the endpoint
values telescope. -/
theorem gluedAngularIncrement_eq_sum {n : ℕ} (hn : 0 < meshSize n) (z : Vertices n)
    (w : Fin (meshSize n) → PlanarPath)
    (hEnds : ∀ i, w i 0 = z i.castSucc ∧ w i 1 = z i.succ)
    (y : ℂ) (hy : y ∉ pathTrace (glueMesh z w)) :
    angularIncrement (glueMesh z w) y = ∑ i, angularIncrement (w i) y := by
  let L := logLift (glueMesh z w) y hy
  let f (i : Fin (meshSize n + 1)) : ℝ := (L (meshTime n i)).im
  have hstep (i : Fin (meshSize n)) : angularIncrement (w i) y = f i.succ - f i.castSucc := by
    let Ti : C(unitInterval, unitInterval) := ⟨meshCellParameter i, meshCellParameter_continuous i⟩
    have he (t : unitInterval) : Complex.exp ((L.comp Ti) t) = w i t - y := by
      change Complex.exp (L (meshCellParameter i t)) = w i t - y
      rw [show Complex.exp (L (meshCellParameter i t)) = glueMesh z w (meshCellParameter i t) - y from exp_logLift _ _ _ _,
        glueMesh_meshCellParameter z w hEnds i t]
    rw [angularIncrement_eq_of_log_lift (w i) y (not_mem_pathTrace_of_not_mem_glueMesh hEnds hy i) (L.comp Ti) he]
    change (L (meshCellParameter i 1) - L (meshCellParameter i 0)).im = _
    rw [meshCellParameter_zero, meshCellParameter_one, Complex.sub_im]
  simp_rw [hstep, Finset.sum_sub_distrib]
  have h₀ := Fin.sum_univ_succ f
  have h₁ := Fin.sum_univ_castSucc f
  have htel : (∑ i : Fin (meshSize n), f i.succ) - (∑ i : Fin (meshSize n), f i.castSucc) =
      f (Fin.last (meshSize n)) - f 0 := by linarith only [h₀, h₁]
  rw [htel, angularIncrement, dif_pos hy]
  change (L 1 - L 0).im = (L (meshTime n (Fin.last (meshSize n)))).im - (L (meshTime n 0)).im
  rw [meshTime_last hn, meshTime_zero, Complex.sub_im]

end BrownianWinding

#print axioms BrownianWinding.angularIncrement_eq_of_log_lift
#print axioms BrownianWinding.gluedAngularIncrement_eq_sum

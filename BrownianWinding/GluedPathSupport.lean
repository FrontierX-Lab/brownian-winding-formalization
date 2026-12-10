import BrownianWinding.GluedPieces
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Arithmetic

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators

/-- The mesh cells cover the normalized time interval, including both endpoints. -/
theorem exists_meshCellParameter {n : ℕ} (hT : 0 < meshSize n) (t : unitInterval) :
    ∃ (i : Fin (meshSize n)) (s : unitInterval), meshCellParameter i s = t := by
  let T := meshSize n
  let a : ℝ := (T : ℝ) * (t : ℝ)
  let j := min ⌊a⌋₊ (T - 1)
  have hj : j < T := (min_le_right _ _).trans_lt (by omega)
  have hT₀ : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have ha₀ : 0 ≤ a := mul_nonneg hT₀.le t.2.1
  have haT : a ≤ (T : ℝ) := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left t.2.2 hT₀.le)
  have hja : (j : ℝ) ≤ a := by
    have hjFloor : (j : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
    exact hjFloor.trans (Nat.floor_le ha₀)
  have haj : a ≤ (j : ℝ) + 1 := by
    dsimp only [j]
    rcases le_total ⌊a⌋₊ (T - 1) with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one a).le
    · rw [min_eq_right h, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one, sub_add_cancel]
      exact haT
  let s : unitInterval := ⟨a - (j : ℝ), ⟨sub_nonneg.mpr hja, sub_le_iff_le_add'.2 haj⟩⟩
  refine ⟨⟨j, hj⟩, s, Subtype.ext ?_⟩
  change ((j : ℝ) + (a - (j : ℝ))) / (T : ℝ) = (t : ℝ)
  rw [show (j : ℝ) + (a - (j : ℝ)) = a by ring]
  exact mul_div_cancel_left₀ _ hT₀.ne'

/-- The initial and terminal values of a glued path are the polygon endpoints. -/
theorem glueMesh_endpoint_eq_polygon {n : ℕ} (z : Vertices n)
    (w : Fin (meshSize n) → PlanarPath) :
    glueMesh z w 0 = meshPolygon z 0 ∧ glueMesh z w 1 = meshPolygon z 1 := by
  have hzero (i : Fin (meshSize n)) : cellTime i 0 = 0 := by
    apply Subtype.ext
    change min 1 (max 0 ((meshSize n : ℝ) * 0 - (i.val : ℝ))) = 0
    rw [mul_zero, max_eq_left (sub_nonpos.mpr (Nat.cast_nonneg _)), min_eq_right zero_le_one]
  have hone (i : Fin (meshSize n)) : cellTime i 1 = 1 := by
    apply Subtype.ext
    change min 1 (max 0 ((meshSize n : ℝ) * 1 - (i.val : ℝ))) = 1
    have hi : (i.val : ℝ) + 1 ≤ (meshSize n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    rw [mul_one, min_eq_left (le_max_of_le_right (by linarith only [hi]))]
  exact ⟨by simp [glueMesh, hzero], by simp [glueMesh, hone]⟩

/-- Gluing is measurable in the collection of continuous paths. -/
theorem measurable_glueMesh {n : ℕ} (z : Vertices n) : Measurable (glueMesh z) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  let f (i : Fin (meshSize n)) (w : Fin (meshSize n) → PlanarPath) : ℂ :=
    let u := cellTime i t
    w i u - ((1 - (u : ℝ)) • w i 0 + (u : ℝ) • w i 1)
  have hf (i : Fin (meshSize n)) : Measurable (f i) := by
    have hEval (s : unitInterval) : Measurable (fun w : Fin (meshSize n) → PlanarPath => w i s) :=
      (ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)
    let s := cellTime i t
    change Measurable (fun w : Fin (meshSize n) → PlanarPath =>
      w i s - ((1 - (s : ℝ)) • w i 0 + (s : ℝ) • w i 1))
    exact (hEval s).sub (((hEval 0).const_smul (1 - (s : ℝ))).add ((hEval 1).const_smul (s : ℝ)))
  change Measurable (fun w => meshPolygon z t + ∑ i, f i w)
  exact measurable_const.add (Finset.measurable_fun_sum _ (fun i _ => hf i))

end BrownianWinding

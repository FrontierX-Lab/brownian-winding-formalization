import BrownianWinding.AffineChord
import BrownianWinding.GluedAngular
import BrownianWinding.GluedPathSupport
import Mathlib.Tactic.Positivity

namespace BrownianWinding

open Set
open scoped BigOperators

/-- The sum of the principal arguments of the oriented polygon edges around an observation point. -/
noncomputable def meshPolygonPrincipalAngleSum {n : ℕ} (z : Vertices n) (y : ℂ) : ℝ :=
  ∑ i : Fin (meshSize n), Complex.arg ((z i.succ - y) / (z i.castSucc - y))

/-- Each polygon edge contributes its principal angle at points off the trace. -/
theorem angularIncrement_meshPolygon_eq_principalAngleSum {n : ℕ} (hn : 0 < meshSize n)
    (z : Vertices n) (y : ℂ) (hy : y ∉ pathTrace (meshPolygon z)) :
    angularIncrement (meshPolygon z) y = meshPolygonPrincipalAngleSum z y := by
  let edge (i : Fin (meshSize n)) := affineChordPath (z i.castSucc) (z i.succ)
  have hEnds (i : Fin (meshSize n)) : edge i 0 = z i.castSucc ∧ edge i 1 = z i.succ :=
    ⟨affineChordPath_zero _ _, affineChordPath_one _ _⟩
  have hGlue : glueMesh z edge = meshPolygon z := by
    ext t
    obtain ⟨i, s, hts⟩ := exists_meshCellParameter hn t
    rw [← hts, glueMesh_meshCellParameter z edge hEnds, meshPolygon_meshCellParameter] <;> rfl
  have hOffGlue : y ∉ pathTrace (glueMesh z edge) := by rwa [hGlue]
  calc
    angularIncrement (meshPolygon z) y = ∑ i, angularIncrement (edge i) y := by
      rw [← hGlue, gluedAngularIncrement_eq_sum hn z edge hEnds y hOffGlue]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact angularIncrement_affineChordPath (z i.castSucc) (z i.succ) y
        (not_mem_pathTrace_of_not_mem_glueMesh hEnds hOffGlue i)

/-- The index is the sum of the edge angles with the principal endpoint
angle subtracted as the closing correction. -/
theorem meshPolygon_index_mul_two_pi_eq {n : ℕ} (hn : 0 < meshSize n)
    (z : Vertices n) (y : ℂ) (hy : y ∉ pathTrace (meshPolygon z)) :
    (chordClosedIndex (meshPolygon z) y : ℝ) * (2 * Real.pi) =
      meshPolygonPrincipalAngleSum z y -
        Complex.arg ((meshPolygon z 1 - y) / (meshPolygon z 0 - y)) := by
  have h := angularIncrement_eq_arg_add_index (meshPolygon z) y hy
  rw [angularIncrement_meshPolygon_eq_principalAngleSum hn z y hy] at h
  linarith only [h]

/-- An edge-angle bound costs at most one half-turn when closing the polygon. -/
theorem meshPolygon_abs_index_le_of_principalAngleSum_le {n : ℕ} (hn : 0 < meshSize n)
    (z : Vertices n) (y : ℂ) (hy : y ∉ pathTrace (meshPolygon z)) {B : ℝ}
    (hB : |meshPolygonPrincipalAngleSum z y| ≤ B) :
    |(chordClosedIndex (meshPolygon z) y : ℝ)| ≤ (B + Real.pi) / (2 * Real.pi) := by
  let A := meshPolygonPrincipalAngleSum z y
  let C := Complex.arg ((meshPolygon z 1 - y) / (meshPolygon z 0 - y))
  have hπ : 0 < 2 * Real.pi := by positivity
  apply (le_div_iff₀ hπ).2
  calc
    _ = |(chordClosedIndex (meshPolygon z) y : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_nonneg hπ.le]
    _ = |A - C| := congrArg abs (meshPolygon_index_mul_two_pi_eq hn z y hy)
    _ ≤ |A - 0| + |0 - C| := abs_sub_le A 0 C
    _ ≤ B + Real.pi := by
      rw [sub_zero, zero_sub, abs_neg]
      exact add_le_add hB (Complex.abs_arg_le_pi _)

/-- The polygon takes values in the same radius bound as its vertices. -/
theorem norm_meshPolygon_le_of_vertices {n : ℕ} (hn : 0 < meshSize n)
    (z : Vertices n) {R : ℝ} (hZ : ∀ i, ‖z i‖ ≤ R) : ‖meshPolygon z‖ ≤ R := by
  have hR : 0 ≤ R := (norm_nonneg (z 0)).trans (hZ 0)
  apply (ContinuousMap.norm_le (meshPolygon z) hR).2
  intro t
  obtain ⟨i, s, hts⟩ := exists_meshCellParameter hn t
  rw [← hts, meshPolygon_meshCellParameter]
  have hs₀ : 0 ≤ (s : ℝ) := s.2.1
  have hs₁ : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  calc
    _ ≤ ‖(1 - (s : ℝ)) • z i.castSucc‖ + ‖(s : ℝ) • z i.succ‖ := norm_add_le _ _
    _ = (1 - (s : ℝ)) * ‖z i.castSucc‖ + (s : ℝ) * ‖z i.succ‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₁, Real.norm_of_nonneg hs₀]
    _ ≤ (1 - (s : ℝ)) * R + (s : ℝ) * R :=
      add_le_add (mul_le_mul_of_nonneg_left (hZ i.castSucc) hs₁)
        (mul_le_mul_of_nonneg_left (hZ i.succ) hs₀)
    _ = R := by ring


end BrownianWinding

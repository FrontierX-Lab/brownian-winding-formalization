import BrownianWinding.MeshCore
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Set
open scoped BigOperators

/-- Embed a bridge's local time into its mesh interval on the unit interval. -/
noncomputable def meshCellParameter {n : ℕ} (i : Fin (meshSize n)) (s : unitInterval) :
    unitInterval :=
  ⟨((i.val : ℝ) + (s : ℝ)) / (meshSize n : ℝ), by
    have hT : (0 : ℝ) < (meshSize n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have hi : (i.val : ℝ) + 1 ≤ (meshSize n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) s.2.1) hT.le, (div_le_one hT).2 ?_⟩
    linarith [s.2.2]⟩

private theorem meshCell_scaled {n : ℕ} (i : Fin (meshSize n)) (s : unitInterval) :
    (meshSize n : ℝ) * (meshCellParameter i s : ℝ) = (i.val : ℝ) + (s : ℝ) := by
  have hT : (0 : ℝ) < (meshSize n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  change (meshSize n : ℝ) * (((i.val : ℝ) + (s : ℝ)) / (meshSize n : ℝ)) = _
  exact mul_div_cancel₀ _ hT.ne'

/-- The clipped cell parameter equals the specified local time on its own cell. -/
theorem cellTime_meshCellParameter {n : ℕ} (i : Fin (meshSize n)) (s : unitInterval) :
    cellTime i (meshCellParameter i s) = s := by
  apply Subtype.ext
  change min 1 (max 0 ((meshSize n : ℝ) * (meshCellParameter i s : ℝ) - (i.val : ℝ))) = (s : ℝ)
  rw [meshCell_scaled, add_sub_cancel_left, max_eq_right s.2.1, min_eq_right s.2.2]

private theorem cellTime_meshCellParameter_of_lt {n : ℕ} {i j : Fin (meshSize n)}
    (hji : j.val < i.val) (s : unitInterval) : cellTime j (meshCellParameter i s) = 1 := by
  apply Subtype.ext
  change min 1 (max 0 ((meshSize n : ℝ) * (meshCellParameter i s : ℝ) - (j.val : ℝ))) = 1
  have hji' : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hji
  rw [meshCell_scaled]
  exact min_eq_left (le_max_of_le_right (by linarith [s.2.1]))

private theorem cellTime_meshCellParameter_of_gt {n : ℕ} {i j : Fin (meshSize n)}
    (hij : i.val < j.val) (s : unitInterval) : cellTime j (meshCellParameter i s) = 0 := by
  apply Subtype.ext
  change min 1 (max 0 ((meshSize n : ℝ) * (meshCellParameter i s : ℝ) - (j.val : ℝ))) = 0
  have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
  rw [meshCell_scaled, max_eq_left (by linarith [s.2.2]), min_eq_right zero_le_one]

/-- On one mesh interval the polygon is the affine chord between its two vertices. -/
theorem meshPolygon_meshCellParameter {n : ℕ} (z : Vertices n) (i : Fin (meshSize n))
    (s : unitInterval) :
    meshPolygon z (meshCellParameter i s) =
      (1 - (s : ℝ)) • z i.castSucc + (s : ℝ) • z i.succ := by
  classical
  change (∑ j : Fin (meshSize n + 1),
    max 0 (1 - |(meshSize n : ℝ) * (meshCellParameter i s : ℝ) - (j.val : ℝ)|) • z j) = _
  rw [meshCell_scaled]
  let f (j : Fin (meshSize n + 1)) : ℂ :=
    max 0 (1 - |(i.val : ℝ) + (s : ℝ) - (j.val : ℝ)|) • z j
  have hd : i.castSucc ≠ i.succ := by
    intro he
    have hh : i.val = i.val + 1 := congrArg Fin.val he
    omega
  have hzero (j : Fin (meshSize n + 1)) (hj₀ : j ≠ i.castSucc) (hj₁ : j ≠ i.succ) : f j = 0 := by
    have hval₀ : j.val ≠ i.val := fun h => hj₀ (Fin.ext h)
    have hval₁ : j.val ≠ i.val + 1 := fun h => hj₁ (Fin.ext h)
    have hcases : j.val < i.val ∨ i.val + 1 < j.val := by omega
    have hlb : 1 ≤ |(i.val : ℝ) + (s : ℝ) - (j.val : ℝ)| := by
      rcases hcases with hsmall | hlarge
      · have hh : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hsmall
        exact (show 1 ≤ (i.val : ℝ) + (s : ℝ) - (j.val : ℝ) by linarith [s.2.1]).trans
          (le_abs_self _)
      · have hh : (i.val : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlarge
        exact (show 1 ≤ -((i.val : ℝ) + (s : ℝ) - (j.val : ℝ)) by linarith [s.2.2]).trans
          (neg_le_abs _)
    change max 0 (1 - |(i.val : ℝ) + (s : ℝ) - (j.val : ℝ)|) • z j = 0
    rw [max_eq_left (sub_nonpos.mpr hlb), zero_smul]
  have hleft : f i.castSucc = (1 - (s : ℝ)) • z i.castSucc := by
    change max 0 (1 - |(i.val : ℝ) + (s : ℝ) - (i.val : ℝ)|) • z i.castSucc = _
    rw [add_sub_cancel_left, abs_of_nonneg s.2.1, max_eq_right (sub_nonneg.mpr s.2.2)]
  have hright : f i.succ = (s : ℝ) • z i.succ := by
    change max 0 (1 - |(i.val : ℝ) + (s : ℝ) - (i.succ.val : ℝ)|) • z i.succ = _
    have harg : (i.val : ℝ) + (s : ℝ) - (i.succ.val : ℝ) = (s : ℝ) - 1 := by
      rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [harg, abs_of_nonpos (sub_nonpos.mpr s.2.2),
      show 1 - (-((s : ℝ) - 1)) = (s : ℝ) by ring, max_eq_right s.2.1]
  change (∑ j, f j) = _
  have hsum : (∑ j ∈ ({i.castSucc, i.succ} : Finset (Fin (meshSize n + 1))), f j) = ∑ j, f j := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    have hj' : j ≠ i.castSucc ∧ j ≠ i.succ := by simpa using hj
    exact hzero j hj'.1 hj'.2
  rw [← hsum, Finset.sum_pair hd, hleft, hright]

/-- Gluing evaluates to the given bridge at every time of its own cell. -/
theorem glueMesh_meshCellParameter {n : ℕ} (z : Vertices n) (w : Fin (meshSize n) → PlanarPath)
    (hEnds : ∀ i, w i 0 = z i.castSucc ∧ w i 1 = z i.succ)
    (i : Fin (meshSize n)) (s : unitInterval) :
    glueMesh z w (meshCellParameter i s) = w i s := by
  classical
  let f (j : Fin (meshSize n)) : ℂ :=
    let u := cellTime j (meshCellParameter i s)
    w j u - ((1 - (u : ℝ)) • w j 0 + (u : ℝ) • w j 1)
  have hsum : (∑ j, f j) = w i s - ((1 - (s : ℝ)) • w i 0 + (s : ℝ) • w i 1) := by
    rw [Finset.sum_eq_single i]
    · dsimp [f]
      rw [cellTime_meshCellParameter]
    · intro j _ hji
      rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun h => hji (Fin.ext h)) with h | h
      · simp [f, cellTime_meshCellParameter_of_lt h]
      · simp [f, cellTime_meshCellParameter_of_gt h]
    · simp
  change meshPolygon z (meshCellParameter i s) + (∑ j, f j) = _
  rw [meshPolygon_meshCellParameter, hsum, (hEnds i).1, (hEnds i).2]
  abel

/-- Avoidance of the glued trace implies avoidance of each constituent bridge. -/
theorem not_mem_pathTrace_of_not_mem_glueMesh {n : ℕ} {z : Vertices n}
    {w : Fin (meshSize n) → PlanarPath} (hEnds : ∀ i, w i 0 = z i.castSucc ∧ w i 1 = z i.succ)
    {y : ℂ} (hy : y ∉ pathTrace (glueMesh z w)) (i : Fin (meshSize n)) : y ∉ pathTrace (w i) := by
  rintro ⟨s, hs⟩
  exact hy ⟨meshCellParameter i s, (glueMesh_meshCellParameter z w hEnds i s).trans hs⟩

end BrownianWinding

#print axioms BrownianWinding.cellTime_meshCellParameter
#print axioms BrownianWinding.meshPolygon_meshCellParameter
#print axioms BrownianWinding.glueMesh_meshCellParameter
#print axioms BrownianWinding.not_mem_pathTrace_of_not_mem_glueMesh

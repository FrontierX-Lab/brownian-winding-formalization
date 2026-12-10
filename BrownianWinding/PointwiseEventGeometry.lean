import BrownianWinding.PointwiseLeaves
import BrownianWinding.PathContinuity
import BrownianWinding.GluedPathSupport

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators

/-- A point avoided by every constituent bridge is avoided by the glued path. -/
theorem glueMesh_avoids_of_all_avoid {n : ℕ} (hT : 0 < meshSize n) {z : Vertices n}
    {w : Fin (meshSize n) → PlanarPath} (hEnds : ∀ i, w i 0 = z i.castSucc ∧ w i 1 = z i.succ)
    {y : ℂ} (hAvoid : ∀ i, y ∉ pathTrace (w i)) : y ∉ pathTrace (glueMesh z w) := by
  rintro ⟨t, ht⟩
  obtain ⟨i, s, hs⟩ := exists_meshCellParameter hT t
  rw [← hs, glueMesh_meshCellParameter z w hEnds] at ht
  exact hAvoid i ⟨s, ht⟩

open Classical in
/-- The geometric sector event is the exact sum atom in the confined active coordinates. -/
theorem mem_glued_sector_iff_active_sum {n : ℕ} {κ : ℝ} (hT : 0 < meshSize n)
    {z : Vertices n} {w : Fin (meshSize n) → PlanarPath}
    (hEnds : ∀ i, w i 0 = z i.castSucc ∧ w i 1 = z i.succ)
    (hConfined : ∀ i, w i ∈ staysIn (confinementDisk κ z i))
    {y : ℂ} (hy : y ∉ polygonTube z) (hAvoid : ∀ i, y ∉ pathTrace (w i))
    (c : Convention) (k : ℤ) :
    y ∈ sector c (glueMesh z w) k ↔
      (∑ j : Fin (overlapCount κ z y), chordClosedIndex (w (activeBridgeEnumeration κ z y j).val) y) =
        targetIndex (meshPolygon z) c k y - chordClosedIndex (meshPolygon z) y := by
  have hTrace := glueMesh_avoids_of_all_avoid hT hEnds hAvoid
  obtain ⟨hStart, hEnd⟩ := glueMesh_endpoint_eq_polygon z w
  have hChord : y ∉ closingChord (glueMesh z w) := by
    intro ht
    apply hy
    have ht' : y ∈ closingChord (meshPolygon z) := by simpa [closingChord, hStart, hEnd] using ht
    exact ⟨y, Or.inr ht', by rw [dist_self]; unfold tubeRadius; positivity⟩
  have hTarget : targetIndex (glueMesh z w) c k y = targetIndex (meshPolygon z) c k y := by
    simp only [targetIndex, hStart, hEnd]
  let f (i : Fin (meshSize n)) := chordClosedIndex (w i) y
  have hSum : (∑ i : Fin (meshSize n), if y ∈ confinementDisk κ z i then f i else 0) =
      ∑ j : Fin (overlapCount κ z y), f (activeBridgeEnumeration κ z y j).val := by
    have hFiltered : (∑ i ∈ activeBridgeIndices κ z y, f i) =
        ∑ i : Fin (meshSize n), if y ∈ confinementDisk κ z i then f i else 0 := by
      simp [activeBridgeIndices, Finset.sum_filter]
    rw [← hFiltered, ← Finset.sum_coe_sort]
    exact ((activeBridgeEnumeration κ z y).sum_comp (fun i => f i.val)).symm
  rw [mem_sector_iff_targetIndex _ _ _ _ hTrace hChord,
    gluedIndex_eq_sum z w hEnds hConfined y hy hTrace, hTarget]
  change chordClosedIndex (meshPolygon z) y + _ = _ ↔ _
  rw [hSum]
  simp only [f]
  omega

#print axioms glueMesh_avoids_of_all_avoid
#print axioms mem_glued_sector_iff_active_sum

end BrownianWinding
